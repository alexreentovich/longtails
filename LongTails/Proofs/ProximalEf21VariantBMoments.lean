import LongTails.Proofs.ProximalEf21VariantBTrace

open MeasureTheory ProbabilityTheory OracleTemplate
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (t B T ell depth)
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21AverageMoments
open LongTails.Proofs.ProximalEf21Regularity
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21MomentCalculus
open LongTails.Proofs.ProximalEf21SetupGeometry

variable {p : Params} {I : Instance p}
variable (O : Oracle (Query p) (Reply p) 4)

lemma B_pos (p : Params) : 0 < B p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma ell_pos (hp : spec.valid p) : 0 < ell p := by
  have hL : 0 < p.L := hp.2.1
  have hR : 0 < p.R := hp.2.2.1
  have hσ : 0 ≤ p.σ := hp.2.2.2.1
  unfold ell
  positivity

def momentClock (p : Params) : ℕ → ℕ
  | 0 => 0
  | k + 1 => momentClock p k + B p + depth p k + 1

def noise (I : Instance p) (O : Oracle (Query p) (Reply p) 4)
    (k : ℕ) (ω : Randomness p O) (i : Fin p.workers) : Point p :=
  batch O k (run O k) ω i - gradient (I.f i) (y k (run O k ω))

structure Regular (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (ho : OracleAssumptions p I O) (k : ℕ) : Prop where
  history_length : ∀ ω, (run O k ω).hist.length = momentClock p k
  history_measurable : @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => (run O k ω).hist)
  x_measurable : @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => (run O k ω).x)
  u_measurable : @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => (run O k ω).u)
  h_measurable : ∀ i, @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => (run O k ω).h i)
  e_measurable : ∀ i, @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => (run O k ω).e i)
  x_memLp : MemLp (fun ω => (run O k ω).x) 2 (executionMeasure p O)
  u_memLp : MemLp (fun ω => (run O k ω).u) 2 (executionMeasure p O)
  h_memLp : ∀ i, MemLp (fun ω => (run O k ω).h i) 2 (executionMeasure p O)
  e_memLp : ∀ i, MemLp (fun ω => (run O k ω).e i) 2 (executionMeasure p O)
  feasible : ∀ ω, I.ψ (run O k ω).x ≠ ⊤
  regularizer_integrable : Integrable (fun ω => psiValue I (run O k ω).x) (executionMeasure p O)

lemma prox_eq (hp : spec.valid p) (ho : OracleAssumptions p I O)
    (k : ℕ) (ω : Randomness p O) :
    (run O (k + 1) ω).x = I.prox (1 / ell p)
      (y k (run O k ω) - (1 / ell p) • workerMean (run O (k + 1) ω).h) := by
  let a := compressed O k (run O k) (depth p k) ω
  exact ho.exactProximal a.2 _ (one_div_pos.mpr (ell_pos hp))
    (y k (run O k ω) - (1 / ell p) • workerMean a.1) (ω.2 a.2.length)

namespace Regular

variable {O} {hp : spec.valid p} {hg : ProblemAssumptions p I}
variable {ho : OracleAssumptions p I O} {k : ℕ}
variable (hr : Regular O hp hg ho k)
include hr

lemma x_global : Measurable (fun ω => (run O k ω).x) :=
  measurable_global O hr.x_measurable

lemma gap_integrable : Integrable
    (fun ω => finiteObjective I (run O k ω).x - finiteObjective I I.xstar)
    (executionMeasure p O) :=
  ((smooth_objective_integrable _ hg hr.x_memLp).add hr.regularizer_integrable).sub
    (integrable_const _)

lemma y_measurable : @Measurable _ _ (pastSpace p O (momentClock p k)) inferInstance
    (fun ω => y k (run O k ω)) :=
  (hr.x_measurable.const_smul (1 - 1 / t k)).add
    (hr.u_measurable.const_smul (1 / t k))

lemma y_memLp : MemLp (fun ω => y k (run O k ω)) 2 (executionMeasure p O) :=
  (hr.x_memLp.const_smul (1 - 1 / t k)).add (hr.u_memLp.const_smul (1 / t k))

lemma batch_measurable (i : Fin p.workers) :
    @Measurable _ _ (pastSpace p O (momentClock p k + B p)) inferInstance
      (fun ω => batch O k (run O k) ω i) := by
  have hm : @Measurable _ _ (pastSpace p O (momentClock p k + B p)) inferInstance
      (fun ω => ∑ j : Fin (B p), rawSample O (fun v => (run O k v).hist)
        (fun v => y k (run O k v)) j.val i ω) := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_enlarge O (k := momentClock p k + j.val + 1)
      (l := momentClock p k + B p) (by omega)
      (raw_sample_predictable O ho _ _ hr.history_measurable hr.y_measurable
        hr.history_length j.val i)
  exact hm.const_smul ((B p : ℝ)⁻¹)

lemma batch_memLp (i : Fin p.workers) :
    MemLp (fun ω => batch O k (run O k) ω i) 2 (executionMeasure p O) := by
  have hl : MemLp
      (fun ω => ∑ j : Fin (B p), rawSample O (fun v => (run O k v).hist)
        (fun v => y k (run O k v)) j.val i ω) 2 (executionMeasure p O) :=
    memLp_finsetSum Finset.univ (fun j _ =>
      (raw_sample_moments O hp hg ho _ _ hr.history_measurable hr.y_measurable
        hr.history_length hr.y_memLp j.val i).1)
  exact hl.const_smul ((B p : ℝ)⁻¹)

lemma target_measurable (i : Fin p.workers) :
    @Measurable _ _ (pastSpace p O (momentClock p k + B p)) inferInstance
      (fun ω => target O k (run O k) ω i) :=
  (hr.batch_measurable i).add
    ((measurable_enlarge O (Nat.le_add_right _ (B p)) (hr.e_measurable i)).const_smul
      (1 / t k))

lemma target_memLp (i : Fin p.workers) :
    MemLp (fun ω => target O k (run O k) ω i) 2 (executionMeasure p O) :=
  (hr.batch_memLp i).add ((hr.e_memLp i).const_smul (1 / t k))

end Regular

structure CompressionMoments (k j : ℕ) : Prop where
  history_length : ∀ ω, (compressed O k (run O k) j ω).2.length =
    momentClock p k + B p + j
  history_measurable :
    @Measurable _ _ (pastSpace p O (momentClock p k + B p + j)) inferInstance
      (fun ω => (compressed O k (run O k) j ω).2)
  h_measurable : ∀ i,
    @Measurable _ _ (pastSpace p O (momentClock p k + B p + j)) inferInstance
      (fun ω => (compressed O k (run O k) j ω).1 i)
  h_memLp : ∀ i,
    MemLp (fun ω => (compressed O k (run O k) j ω).1 i) 2 (executionMeasure p O)
  contract : ∀ i,
    (∫ ω, ‖target O k (run O k) ω i - (compressed O k (run O k) j ω).1 i‖ ^ 2
      ∂executionMeasure p O) ≤
      (1 - p.δ) ^ j * ∫ ω, ‖target O k (run O k) ω i - (run O k ω).h i‖ ^ 2
        ∂executionMeasure p O

namespace Regular

variable {O} {hp : spec.valid p} {hg : ProblemAssumptions p I}
variable {ho : OracleAssumptions p I O} {k : ℕ}
variable (hr : Regular O hp hg ho k)
include hr

lemma compression_zero : CompressionMoments O k 0 := by
  refine ⟨?_, ?_, ?_, hr.h_memLp, ?_⟩
  · exact batch_history_length O _ _ hr.history_length (B p)
  · exact batch_history_predictable O ho _ _ hr.history_measurable hr.y_measurable
      hr.history_length (B p)
  · intro i
    exact measurable_enlarge O (Nat.le_add_right (momentClock p k) (B p))
      (hr.h_measurable i)
  · intro i
    simp only [compressed, pow_zero, one_mul, le_refl]

lemma compression_succ (j : ℕ) (hj : CompressionMoments O k j) :
    CompressionMoments O k (j + 1) := by
  let P := executionMeasure p O
  let l := momentClock p k + B p + j
  let a := compressed O k (run O k) j
  let z := fun ω => target O k (run O k) ω - (a ω).1
  let q : Randomness p O → Fin 4 × Query p := fun ω => (1, (0, (z ω, 0)))
  let r := fun ω => response O (a ω).2 (q ω) ω.2
  have hz : @Measurable _ _ (pastSpace p O l) inferInstance z := by
    let : MeasurableSpace (Randomness p O) := pastSpace p O l
    apply Measurable.of_eval
    intro i
    exact (measurable_enlarge O (Nat.le_add_right _ j)
      (hr.target_measurable i)).sub (hj.h_measurable i)
  have hq : @Measurable _ _ (pastSpace p O l) inferInstance q :=
    measurable_const.prodMk (measurable_const.prodMk (hz.prodMk measurable_const))
  have hrp : @Measurable _ _ (pastSpace p O (l + 1)) inferInstance r :=
    response_predictable O ho _ _ hj.history_measurable hq hj.history_length
  have hzl (i : Fin p.workers) :
      Integrable (fun ω => ‖z ω i‖ ^ 2) P :=
    norm_square_integrable P ((hr.target_memLp i).sub (hj.h_memLp i))
  have hm (i : Fin p.workers) :
      Integrable (fun ω => ‖(r ω).2 i - z ω i‖ ^ 2) P ∧
      (∀ᵐ ω ∂P, condExp (pastSpace p O l) P (fun v => ‖(r v).2 i - z v i‖ ^ 2) ω ≤
        (1 - p.δ) * ‖z ω i‖ ^ 2) :=
    ho.conditionalCompression l (fun ω => (a ω).2) (fun _ => 0) z
      hj.history_measurable measurable_const hz hj.history_length hzl i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    simp only [compressed, appendReply_length, hj.history_length, Nat.add_assoc]
  · exact appendReply_predictable O ho _ _ hj.history_measurable hq hj.history_length
  · intro i
    exact (measurable_enlarge O (Nat.le_succ l) (hj.h_measurable i)).add
      ((measurable_pi_apply i).comp hrp.snd)
  · intro i
    have hc := (measurable_pi_apply i).comp (measurable_global O hrp).snd
    have hzi := (measurable_pi_apply i).comp (measurable_global O hz)
    have he : MemLp (fun ω => (r ω).2 i - z ω i) 2 P :=
      memLp_of_integrable_square P (hc.sub hzi).aestronglyMeasurable (hm i).1
    have hid : (fun ω => (compressed O k (run O k) (j + 1) ω).1 i) =
        (fun ω => target O k (run O k) ω i + ((r ω).2 i - z ω i)) := by
      funext ω
      change (a ω).1 i + (r ω).2 i =
        target O k (run O k) ω i + ((r ω).2 i - (target O k (run O k) ω i - (a ω).1 i))
      abel
    rw [hid]
    exact (hr.target_memLp i).add he
  · intro i
    have hδ : 0 ≤ 1 - p.δ := sub_nonneg.mpr hp.2.2.2.2.2.1
    have hid : (fun ω =>
        ‖target O k (run O k) ω i - (compressed O k (run O k) (j + 1) ω).1 i‖ ^ 2) =
        (fun ω => ‖(r ω).2 i - z ω i‖ ^ 2) := by
      funext ω
      change ‖target O k (run O k) ω i - ((a ω).1 i + (r ω).2 i)‖ ^ 2 =
        ‖(r ω).2 i - (target O k (run O k) ω i - (a ω).1 i)‖ ^ 2
      rw [← sub_sub, norm_sub_rev]
    rw [hid]
    calc
      (∫ ω, ‖(r ω).2 i - z ω i‖ ^ 2 ∂P) =
          ∫ ω, condExp (pastSpace p O l) P (fun v => ‖(r v).2 i - z v i‖ ^ 2) ω ∂P :=
        (integral_condExp (μ := P) (f := fun v => ‖(r v).2 i - z v i‖ ^ 2)
          (past_le O l)).symm
      _ ≤ ∫ ω, (1 - p.δ) * ‖z ω i‖ ^ 2 ∂P :=
        integral_mono_ae integrable_condExp ((hzl i).const_mul _) (hm i).2
      _ = (1 - p.δ) * ∫ ω, ‖z ω i‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (1 - p.δ) * ((1 - p.δ) ^ j *
          ∫ ω, ‖target O k (run O k) ω i - (run O k ω).h i‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (hj.contract i) hδ
      _ = _ := by rw [pow_succ', mul_assoc]

lemma compression_moments (j : ℕ) : CompressionMoments O k j := by
  induction j with
  | zero => exact hr.compression_zero
  | succ j ih => exact hr.compression_succ j ih

lemma next_regular : Regular O hp hg ho (k + 1) := by
  let l := momentClock p k + B p + depth p k
  let a := compressed O k (run O k) (depth p k)
  let v := fun ω => y k (run O k ω) - (1 / ell p) • workerMean (a ω).1
  let P := executionMeasure p O
  have hτ : 0 < 1 / ell p := one_div_pos.mpr (ell_pos hp)
  have hc := hr.compression_moments (depth p k)
  have hle : momentClock p k ≤ l := by unfold l; omega
  have hv : @Measurable _ _ (pastSpace p O l) inferInstance v := by
    have hm : @Measurable _ _ (pastSpace p O l) inferInstance
        (fun ω => ∑ i, (a ω).1 i) :=
      Finset.measurable_sum Finset.univ (fun i _ => hc.h_measurable i)
    exact (measurable_enlarge O hle hr.y_measurable).sub
      ((hm.const_smul ((p.workers : ℝ)⁻¹)).const_smul (1 / ell p))
  have hv2 : MemLp v 2 P :=
    hr.y_memLp.sub ((workerMean_memLp P (fun i ω => (a ω).1 i)
      hc.h_memLp).const_smul (1 / ell p))
  have hq : @Measurable _ _ (pastSpace p O l) inferInstance (proxQuery O k (run O k)) :=
    measurable_const.prodMk (hv.prodMk measurable_const)
  have he : (fun ω => (run O (k + 1) ω).x) =
      (fun ω => I.prox (1 / ell p) (v ω)) := by
    funext ω
    exact prox_eq O hp ho k ω
  have hx : @Measurable _ _ (pastSpace p O (l + 1)) inferInstance
      (fun ω => (run O (k + 1) ω).x) := by
    rw [he]
    exact measurable_enlarge O (Nat.le_succ l) ((hg.proximalMeasurable _ hτ).comp hv)
  have hx2 : MemLp (fun ω => (run O (k + 1) ω).x) 2 P := by
    rw [he]
    exact prox_memLp P hp hg hτ hv2
  have hle' : momentClock p k ≤ l + 1 := hle.trans (Nat.le_succ _)
  have hleB : momentClock p k + B p ≤ l + 1 := by unfold l; omega
  refine ⟨?_, ?_, hx, ?_, ?_, ?_, hx2, ?_, hc.h_memLp, ?_, ?_, ?_⟩
  · intro ω
    change (appendReply (a ω).2 _ _).length = l + 1
    rw [appendReply_length, hc.history_length]
  · exact appendReply_predictable O ho _ _ hc.history_measurable hq hc.history_length
  · exact (hx.const_smul (t k)).sub
      ((measurable_enlarge O hle' hr.x_measurable).const_smul (t k - 1))
  · intro i
    exact measurable_enlarge O (Nat.le_succ l) (hc.h_measurable i)
  · intro i
    exact (measurable_enlarge O hle' (hr.e_measurable i)).add
      (((measurable_enlarge O hleB (hr.batch_measurable i)).sub
        (measurable_enlarge O (Nat.le_succ l) (hc.h_measurable i))).const_smul (t k))
  · exact (hx2.const_smul (t k)).sub (hr.x_memLp.const_smul (t k - 1))
  · intro i
    exact (hr.e_memLp i).add (((hr.batch_memLp i).sub (hc.h_memLp i)).const_smul (t k))
  · intro ω
    rw [prox_eq O hp ho k ω]
    exact hg.proximalFinite _ hτ _
  · have hi := regularizer_at_prox_integrable P hp hg hτ hv2
    apply hi.congr
    filter_upwards [] with ω
    exact congrArg (psiValue I) (prox_eq O hp ho k ω).symm

end Regular

variable (hp : spec.valid p) (hg : ProblemAssumptions p I)
variable (ho : OracleAssumptions p I O)

lemma regular (k : ℕ) : Regular O hp hg ho k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      rfl
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · intro i
      exact (measurable_pi_apply i).comp ((prefix_measurable O 0).fst.snd)
    · intro i
      exact measurable_const
    · exact memLp_const p.x0
    · exact memLp_const p.x0
    · exact ProximalEf21IndependentRegularity.initial_compressed_memLp hg O
    · intro i
      exact memLp_const (0 : Point p)
    · intro ω
      exact hg.initialFinite
    · exact integrable_const (psiValue I p.x0)
  | succ k ih => exact ih.next_regular

lemma noise_eq (I : Instance p) (k : ℕ) (i : Fin p.workers) :
    (fun ω => noise I O k ω i) = batchError O (I := I)
      (fun ω => (run O k ω).hist) (fun ω => y k (run O k ω)) (B p) i := by
  funext ω
  let v : Fin (B p) → Point p := fun j =>
    rawSample O (fun w => (run O k w).hist) (fun w => y k (run O k w)) j.val i ω
  let g := gradient (I.f i) (y k (run O k ω))
  change workerMean v - g = workerMean (fun j => v j - g)
  rw [workerMean_sub, workerMean_const (B_pos p)]

include hp hg ho

lemma noise_memLp (k : ℕ) (i : Fin p.workers) :
    MemLp (fun ω => noise I O k ω i) 2 (executionMeasure p O) := by
  have hr := regular O hp hg ho k
  exact (hr.batch_memLp i).sub (gradient_memLp _ hg i hr.y_memLp)

lemma mean_noise_memLp (k : ℕ) :
    MemLp (fun ω => workerMean (noise I O k ω)) 2 (executionMeasure p O) :=
  workerMean_memLp _ (fun i ω => noise I O k ω i) (noise_memLp O hp hg ho k)

lemma noise_variance (k : ℕ) (i : Fin p.workers) :
    (∫ ω, ‖noise I O k ω i‖ ^ 2 ∂executionMeasure p O) ≤ p.σ ^ 2 / (B p : ℝ) := by
  have hr := regular O hp hg ho k
  have hm := batch_error_moments O hp hg ho (B_pos p) _ _
    hr.history_measurable hr.y_measurable hr.history_length hr.y_memLp i
  rw [← noise_eq O I k i] at hm
  exact conditional_variance_to_integral (executionMeasure p O) (pastSpace p O (momentClock p k))
    (past_le O _) _ _ hm.2.2

lemma mean_noise_variance (k : ℕ) :
    (∫ ω, ‖workerMean (noise I O k ω)‖ ^ 2 ∂executionMeasure p O) ≤
      (p.σ ^ 2 / (B p : ℝ)) / (p.workers : ℝ) := by
  have hr := regular O hp hg ho k
  have hm := batch_worker_mean_variance O hp hg ho (B_pos p) _ _
    hr.history_measurable hr.y_measurable hr.history_length hr.y_memLp
  simp_rw [← noise_eq O I k] at hm
  exact hm

lemma noise_centered (k : ℕ) :
    (∫ ω, ⟪(run O k ω).u - I.xstar, workerMean (noise I O k ω)⟫_ℝ
      ∂executionMeasure p O) = 0 := by
  have hr := regular O hp hg ho k
  refine mean_noise_orthogonal (executionMeasure p O) (pastSpace p O (momentClock p k))
    (past_le O _) (fun i ω => noise I O k ω i) (noise_memLp O hp hg ho k) ?_
    (fun ω => (run O k ω).u - I.xstar) (hr.u_memLp.sub (memLp_const _))
    (hr.u_measurable.sub measurable_const).aestronglyMeasurable
  intro i
  rw [noise_eq O I k i]
  exact (batch_error_moments O hp hg ho (B_pos p) _ _
    hr.history_measurable hr.y_measurable hr.history_length hr.y_memLp i).2.1

lemma compression_bound (k : ℕ) (i : Fin p.workers) :
    (∫ ω, ‖target O k (run O k) ω i - (run O (k + 1) ω).h i‖ ^ 2
      ∂executionMeasure p O) ≤
    (1 - p.δ) ^ depth p k * ∫ ω, ‖target O k (run O k) ω i - (run O k ω).h i‖ ^ 2
      ∂executionMeasure p O :=
  ((regular O hp hg ho k).compression_moments (depth p k)).contract i

lemma scaled_compression (k : ℕ) (i : Fin p.workers) :
    (∫ ω, ‖(run O (k + 1) ω).e i‖ ^ 2 ∂executionMeasure p O) ≤
    (1 - p.δ) ^ depth p k *
      ∫ ω, ‖t k • (target O k (run O k) ω i - (run O k ω).h i)‖ ^ 2
        ∂executionMeasure p O := by
  have ht : 0 < t k := by unfold t; positivity
  have hid (ω : Randomness p O) :
      (run O (k + 1) ω).e i = t k •
        (target O k (run O k) ω i - (run O (k + 1) ω).h i) := by
    change (run O k ω).e i + t k • (batch O k (run O k) ω i - (run O (k + 1) ω).h i)
      = t k • (batch O k (run O k) ω i + (1 / t k) • (run O k ω).e i -
         (run O (k + 1) ω).h i)
    rw [smul_sub, smul_sub, smul_add, smul_smul, mul_one_div_cancel ht.ne', one_smul]
    abel
  simp_rw [hid, norm_smul, mul_pow, integral_const_mul]
  rw [mul_left_comm ((1 - p.δ) ^ depth p k)]
  exact mul_le_mul_of_nonneg_left (compression_bound O hp hg ho k i) (sq_nonneg _)

end LongTails.Proofs.ProximalEf21VariantB
