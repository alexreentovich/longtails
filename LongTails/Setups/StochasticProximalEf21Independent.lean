import LongTails.Setups.StochasticProximalEf21
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace LongTails.Setups.StochasticProximalEf21Independent

open OracleTemplate

abbrev Public := LongTails.Setups.StochasticProximalEf21.Public
abbrev Params := Public
abbrev Point (p : Public) := LongTails.Setups.StochasticProximalEf21.Point p
abbrev WorkerVectors (p : Public) := LongTails.Setups.StochasticProximalEf21.WorkerVectors p
abbrev InitialMemories (p : Public) := LongTails.Setups.StochasticProximalEf21.InitialMemories p
abbrev Instance (p : Public) := LongTails.Setups.StochasticProximalEf21.Instance p
abbrev ProblemAssumptions (p : Public) (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.ProblemAssumptions p I
abbrev Query (p : Public) := Point p × (WorkerVectors p × ℝ)
abbrev Reply (p : Public) := Point p × WorkerVectors p
abbrev History (p : Public) := List ((Fin 4 × Query p) × Reply p)
abbrev Output (p : Public) := Point p × (ℕ × (ℕ × ℕ))

abbrev smoothObjective {p : Public} (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.smoothObjective I
abbrev objective {p : Public} (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.objective I
abbrev finiteObjective {p : Public} (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.finiteObjective I
abbrev initialCompressionError (p : Public) :=
  LongTails.Setups.StochasticProximalEf21.initialCompressionError p
abbrev initialMomentumError {p : Public} (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.initialMomentumError I
abbrev initialGap {p : Public} (I : Instance p) :=
  LongTails.Setups.StochasticProximalEf21.initialGap I

noncomputable def regularization (p : Public) (s : ℕ) : ℝ := 2 * p.L / (2 : ℝ) ^ s
noncomputable def executionStep (p : Public) (s : ℕ) : ℝ :=
  if 0 < p.σ then
    min (p.δ / (1572864 * p.L))
      (p.R * Real.sqrt (p.δ / (1572864 * p.L)) *
        Real.sqrt (regularization p s) / p.σ)
  else p.δ / (1572864 * p.L)
noncomputable def momentum (p : Public) (s : ℕ) : ℝ := regularization p s * executionStep p s
noncomputable def finalStage (p : Public) : ℕ := ⌈Real.log (32768 * p.L * p.R ^ 2 / p.ε) / Real.log 2⌉₊
noncomputable def batchSize (p : Public) (s : ℕ) : ℕ :=
  max 1 ⌈executionStep p s * p.σ ^ 2 / ((p.workers : ℝ) * regularization p s * p.R ^ 2)⌉₊
noncomputable def stageLength (p : Public) (s : ℕ) : ℕ :=
  if s = 0 then
    ⌈512 / (regularization p 0 * executionStep p 0) *
      Real.log (2 + 2 * p.H / (8192 * regularization p 0 * p.R ^ 2))⌉₊
  else ⌈512 * Real.log 16 / (regularization p s * executionStep p s)⌉₊

noncomputable def iterationCount (p : Public) : ℕ :=
  ∑ s ∈ Finset.range (finalStage p + 1), stageLength p s

noncomputable def samplesPerWorker (p : Public) : ℕ :=
  ∑ s ∈ Finset.range (finalStage p + 1), batchSize p s * stageLength p s

noncomputable def allWorkerSamples (p : Public) : ℕ := p.workers * samplesPerWorker p
noncomputable def allWorkerMessages (p : Public) : ℕ := p.workers * iterationCount p

structure State (p : Public) where
  stage : ℕ
  iteration : ℕ
  phase : ℕ
  batchDraws : ℕ
  x : Point p
  m : WorkerVectors p
  v : WorkerVectors p
  accumulator : WorkerVectors p
  samples : ℕ
  rounds : ℕ
  proxCalls : ℕ

noncomputable def initialState (p : Public) (seed : InitialMemories p) : State p where
  stage := 0
  iteration := 0
  phase := 0
  batchDraws := 0
  x := p.x0
  m := seed.1
  v := seed.2
  accumulator := 0
  samples := 0
  rounds := 0
  proxCalls := 0

noncomputable def methodQuery (p : Public) (s : State p) : Fin 4 × Query p :=
  if s.stage > finalStage p then
    (3, (s.x, 0))
  else if s.phase = 0 then
    (2, (s.x - executionStep p s.stage • ((p.workers : ℝ)⁻¹ • ∑ i, s.v i), (0, executionStep p s.stage)))
  else if s.phase = 1 then
    (0, (s.x, 0))
  else
    (1, (s.x, ((fun i => s.m i - s.v i), 0)))

noncomputable def methodUpdate (p : Public) (s : State p) (reply : Reply p) : State p :=
  if s.stage > finalStage p then
    s
  else if s.phase = 0 then
    { s with
      x := reply.1
      phase := 1
      batchDraws := 0
      accumulator := 0
      proxCalls := s.proxCalls + 1 }
  else if s.phase = 1 then
    let sums : WorkerVectors p := fun i => s.accumulator i + reply.2 i
    if s.batchDraws + 1 < batchSize p s.stage then
      { s with
        batchDraws := s.batchDraws + 1
        accumulator := sums
        samples := s.samples + 1 }
    else
      { s with
        m := fun i =>
          (1 - momentum p s.stage) • s.m i +
          momentum p s.stage •
            ((batchSize p s.stage : ℝ)⁻¹ • sums i +
              regularization p s.stage • (s.x - p.x0))
        phase := 2
        batchDraws := 0
        accumulator := 0
        samples := s.samples + 1 }
  else
    let compressed : WorkerVectors p := fun i => s.v i + reply.2 i
    if s.iteration + 1 < stageLength p s.stage then
      { s with
        iteration := s.iteration + 1
        phase := 0
        v := compressed
        rounds := s.rounds + 1 }
    else
      { s with
        stage := s.stage + 1
        iteration := 0
        phase := 0
        v := compressed
        rounds := s.rounds + 1 }

noncomputable def methodOutput {p : Public} (s : State p) : Output p :=
  (s.x, (s.samples, (s.rounds, s.proxCalls)))

noncomputable def method (p : Public) : Algorithm (Query p) (Reply p) (Output p) 4 where
  Seed := InitialMemories p
  law := p.initialLaw
  State := State p
  initial := initialState p
  query := methodQuery p
  update := methodUpdate p
  output := methodOutput

abbrev Tape {p : Public} (O : Oracle (Query p) (Reply p) 4) :=
  (k : ℕ) → O.Seed k

abbrev Randomness (p : Public) (O : Oracle (Query p) (Reply p) 4) :=
  InitialMemories p × Tape O

noncomputable def executionMeasure (p : Public)
    (O : Oracle (Query p) (Reply p) 4) : Measure (Randomness p O) :=
  (p.initialLaw : Measure _).prod (O.law : Measure _)

@[instance_reducible]
noncomputable def pastSpace (p : Public) (O : Oracle (Query p) (Reply p) 4)
    (k : ℕ) : MeasurableSpace (Randomness p O) :=
  MeasurableSpace.comap
    (fun ω : Randomness p O => (ω.1, fun j : Fin k => ω.2 j.val))
    inferInstance

noncomputable def response {p : Public} (O : Oracle (Query p) (Reply p) 4)
    (h : History p) (request : Fin 4 × Query p) (ξ : Tape O) : Reply p :=
  O.answer h request (ξ h.length)

/-- Pairwise conditional independence in its scalar L² test-function form.
This avoids imposing a standard Borel hypothesis on the oracle seed space. -/
def ConditionalIndependentTests {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (X Y : Ω → E) : Prop :=
  ∀ (φ ψ : E → ℝ), Measurable φ → Measurable ψ →
    MemLp (fun ω => φ (X ω)) 2 P → MemLp (fun ω => ψ (Y ω)) 2 P →
    condExp m P (fun ω => φ (X ω) * ψ (Y ω)) =ᵐ[P]
      fun ω => condExp m P (fun ω' => φ (X ω')) ω *
        condExp m P (fun ω' => ψ (Y ω')) ω

structure OracleAssumptions (p : Public) (I : Instance p)
    (O : Oracle (Query p) (Reply p) 4) : Prop where
  jointMeasurability :
    Measurable (fun z : (History p × (Fin 4 × Query p)) × Tape O =>
      response O z.1.1 z.1.2 z.2)
  gradientMarginals : ∀ (h : History p) (i : Fin p.workers),
    LongTails.Setups.StochasticSmoothAndConvex.IsStochasticGradient
      (Point p) (Tape O) (O.law : Measure _) (I.f i)
      (fun x ξ => (response O h (0, (x, 0)) ξ).2 i) p.σ
  conditionalGradient :
    ∀ (k : ℕ) (h : Randomness p O → History p)
      (x : Randomness p O → Point p),
      @Measurable _ _ (pastSpace p O k) inferInstance h →
      @Measurable _ _ (pastSpace p O k) inferInstance x →
      (∀ ω, (h ω).length = k) →
      Integrable (fun ω => ‖x ω‖ ^ 2) (executionMeasure p O) →
      ∀ i,
        Integrable
          (fun ω => (response O (h ω) (0, (x ω, 0)) ω.2).2 i)
          (executionMeasure p O) ∧
        Integrable
          (fun ω => ‖(response O (h ω) (0, (x ω, 0)) ω.2).2 i -
            gradient (I.f i) (x ω)‖ ^ 2)
          (executionMeasure p O) ∧
        (MeasureTheory.condExp (pastSpace p O k) (executionMeasure p O)
          (fun ω => (response O (h ω) (0, (x ω, 0)) ω.2).2 i)
          =ᵐ[executionMeasure p O] fun ω => gradient (I.f i) (x ω)) ∧
        (∀ᵐ ω ∂(executionMeasure p O),
          MeasureTheory.condExp (pastSpace p O k) (executionMeasure p O)
            (fun ω' => ‖(response O (h ω') (0, (x ω', 0)) ω'.2).2 i -
              gradient (I.f i) (x ω')‖ ^ 2) ω ≤ p.σ ^ 2)
  conditionalWorkerIndependence :
    ∀ (k : ℕ) (h : Randomness p O → History p)
      (x : Randomness p O → Point p),
      @Measurable _ _ (pastSpace p O k) inferInstance h →
      @Measurable _ _ (pastSpace p O k) inferInstance x →
      (∀ ω, (h ω).length = k) →
      Integrable (fun ω => ‖x ω‖ ^ 2) (executionMeasure p O) →
      ∀ i j, i ≠ j →
        ConditionalIndependentTests (pastSpace p O k) (executionMeasure p O)
          (fun ω => (response O (h ω) (0, (x ω, 0)) ω.2).2 i -
            gradient (I.f i) (x ω))
          (fun ω => (response O (h ω) (0, (x ω, 0)) ω.2).2 j -
            gradient (I.f j) (x ω))
  compressionMarginals : ∀ (h : History p) (x : Point p) (z : WorkerVectors p) (i : Fin p.workers),
    Integrable (fun ξ => ‖(response O h (1, (x, (z, 0))) ξ).2 i - z i‖ ^ 2)
      (O.law : Measure _) ∧
    (∫ ξ, ‖(response O h (1, (x, (z, 0))) ξ).2 i - z i‖ ^ 2
      ∂(O.law : Measure _)) ≤ (1 - p.δ) * ‖z i‖ ^ 2
  conditionalCompression :
    ∀ (k : ℕ) (h : Randomness p O → History p)
      (x : Randomness p O → Point p)
      (z : Randomness p O → WorkerVectors p),
      @Measurable _ _ (pastSpace p O k) inferInstance h →
      @Measurable _ _ (pastSpace p O k) inferInstance x →
      @Measurable _ _ (pastSpace p O k) inferInstance z →
      (∀ ω, (h ω).length = k) →
      (∀ i, Integrable (fun ω => ‖z ω i‖ ^ 2) (executionMeasure p O)) →
      ∀ i,
        Integrable
          (fun ω => ‖(response O (h ω) (1, (x ω, (z ω, 0))) ω.2).2 i - z ω i‖ ^ 2)
          (executionMeasure p O) ∧
        (∀ᵐ ω ∂(executionMeasure p O),
          MeasureTheory.condExp (pastSpace p O k) (executionMeasure p O)
            (fun ω' => ‖(response O (h ω') (1, (x ω', (z ω', 0))) ω'.2).2 i -
              z ω' i‖ ^ 2) ω ≤ (1 - p.δ) * ‖z ω i‖ ^ 2)
  exactProximal : ∀ (h : History p) (τ : ℝ), 0 < τ →
    ∀ (x : Point p) (ξ : O.Seed h.length),
      (O.answer h (2, (x, (0, τ))) ξ).1 = I.prox τ x

abbrev spec : Setup where
  numOracles := 4
  Params := Params
  Public := Public
  Instance := Instance
  Query := Query
  Reply := Reply
  Output := Output
  publicInput p := p
  valid q := 0 < q.workers ∧ 0 < q.L ∧ 0 < q.R ∧ 0 ≤ q.σ ∧
    0 < q.δ ∧ q.δ ≤ 1 ∧ 0 < q.ε ∧ q.ε ≤ q.L * q.R ^ 2 ∧ 0 ≤ q.H
  admissible q I O := ProblemAssumptions q I ∧ OracleAssumptions q I O
  successful q I output P :=
    Measurable output ∧
    (∀ᵐ ω ∂(P : Measure _), I.ψ (output ω).1 ≠ ⊤) ∧
    Integrable (fun ω => finiteObjective I (output ω).1 - finiteObjective I I.xstar)
      (P : Measure _) ∧
    (∫ ω, finiteObjective I (output ω).1 - finiteObjective I I.xstar
      ∂(P : Measure _)) ≤ q.ε ∧
    (∀ᵐ ω ∂(P : Measure _),
      (output ω).2.1 = samplesPerWorker q ∧
      (output ω).2.2.1 = iterationCount q ∧
      (output ω).2.2.2 = iterationCount q)
  allowedAlgorithm p A := A = method p

end LongTails.Setups.StochasticProximalEf21Independent
