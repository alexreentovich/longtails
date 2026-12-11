import LongTails.Setups.StochasticProximalEf21Independent

open MeasureTheory OracleTemplate
open scoped BigOperators

noncomputable section

namespace LongTails.Setups.StochasticProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent

def T (p : Params) : ℕ := ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊

def B (p : Params) : ℕ :=
  max 1 ⌈256 * p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * T p * p.ε ^ 2)⌉₊

def D (p : Params) : ℕ := ⌈Real.log (64 * (p.workers : ℝ)) / p.δ⌉₊

def D0 (p : Params) : ℕ := ⌈Real.log (1 + p.H / (p.L * p.R ^ 2)) / p.δ⌉₊

def depth (p : Params) (k : ℕ) : ℕ := D p + if k = 0 then D0 p else 0

def ell (p : Params) : ℝ :=
  8 * p.L + p.σ * (T p : ℝ) * Real.sqrt (T p) / (p.R * Real.sqrt ((p.workers : ℝ) * B p))

def t (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

def calls (p : Params) (i : Fin 4) : ℕ :=
  if i = 0 then T p * B p else if i = 1 then T p * D p + D0 p else if i = 2 then T p else 0

structure BState (p : Params) where
  k : ℕ
  j : ℕ
  r : ℕ
  x : Point p
  u : Point p
  h : WorkerVectors p
  e : WorkerVectors p
  sums : WorkerVectors p

def start (p : Params) (seed : InitialMemories p) : BState p :=
  ⟨0, 0, 0, p.x0, p.x0, seed.2, 0, 0⟩

def extrapolate {p : Params} (s : BState p) : Point p :=
  (1 - 1 / t s.k) • s.x + (1 / t s.k) • s.u

def estimate {p : Params} (s : BState p) : WorkerVectors p :=
  fun i => (B p : ℝ)⁻¹ • s.sums i

def request {p : Params} (s : BState p) : Fin 4 × Query p :=
  if s.j < B p then (0, (extrapolate s, 0))
  else if s.r < depth p s.k then
    (1, (0, ((fun i => estimate s i + (1 / t s.k) • s.e i) - s.h, 0)))
  else
    (2, (extrapolate s - (1 / ell p) • ((p.workers : ℝ)⁻¹ • ∑ i, s.h i), (0, 1 / ell p)))

def receive {p : Params} (s : BState p) (a : Reply p) : BState p :=
  if s.j < B p then { s with j := s.j + 1, sums := s.sums + a.2 }
  else if s.r < depth p s.k then { s with r := s.r + 1, h := s.h + a.2 }
  else
    ⟨s.k + 1, 0, 0, a.1, t s.k • a.1 - (t s.k - 1) • s.x, s.h,
      fun i => s.e i + t s.k • (estimate s i - s.h i), 0⟩

def finish {p : Params} (s : BState p) : Output p :=
  (s.x, s.k * B p + s.j, s.k * D p + (if s.k = 0 then 0 else D0 p) + s.r, s.k)

def method (p : Params) : Algorithm (Query p) (Reply p) (Output p) 4 where
  Seed := InitialMemories p
  law := p.initialLaw
  State := BState p
  initial := start p
  query := request
  update := receive
  output := finish

abbrev spec : Setup where
  numOracles := 4
  Params := Params
  Public := Public
  Instance := Instance
  Query := Query
  Reply := Reply
  Output := Output
  publicInput p := p
  valid := StochasticProximalEf21Independent.spec.valid
  admissible := StochasticProximalEf21Independent.spec.admissible
  successful q I output P :=
    Measurable output ∧
    (∀ᵐ ω ∂(P : Measure _), I.ψ (output ω).1 ≠ ⊤) ∧
    Integrable (fun ω => finiteObjective I (output ω).1 - finiteObjective I I.xstar)
      (P : Measure _) ∧
    (∫ ω, finiteObjective I (output ω).1 - finiteObjective I I.xstar ∂(P : Measure _)) ≤ q.ε ∧
    (∀ᵐ ω ∂(P : Measure _),
      (output ω).2.1 = T q * B q ∧
      (output ω).2.2.1 = T q * D q + D0 q ∧
      (output ω).2.2.2 = T q)
  allowedAlgorithm p A := A = method p

end LongTails.Setups.StochasticProximalEf21VariantB
