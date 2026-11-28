import LongTails.Setups.StochasticProximalEf21Independent
import LongTails.Proofs.ProximalEf21Moments

open MeasureTheory
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentMomentCalculus

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21MomentCalculus
open LongTails.Proofs.ProximalEf21ConditionalBatch
open LongTails.Proofs.ProximalEf21Averages

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The independence assumption is used only to cancel off-diagonal worker terms.
The variance improvement is a conclusion, not an oracle assumption. -/
lemma independent_inner_integral_zero {d : ℕ}
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X Y : Ω → EuclideanSpace ℝ (Fin d))
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXzero : condExp m P X =ᵐ[P] (fun _ => 0))
    (hYzero : condExp m P Y =ᵐ[P] (fun _ => 0))
    (hind : ConditionalIndependentTests (mΩ := mΩ) m P X Y) :
    (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P) = 0 := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  let φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i z => ⟪e i, z⟫_ℝ
  have hφ (i : Fin d) : Measurable (φ i) := by
    exact (continuous_const.inner continuous_id).measurable
  have hφX (i : Fin d) : MemLp (fun ω => φ i (X ω)) 2 P := hX.const_inner (e i)
  have hφY (i : Fin d) : MemLp (fun ω => φ i (Y ω)) 2 P := hY.const_inner (e i)
  have hx0 (i : Fin d) : condExp m P (fun ω => φ i (X ω)) =ᵐ[P] (fun _ => 0) :=
    conditional_inner_centered (mΩ := mΩ) P m hm (fun _ => e i) X
      (memLp_const _) hX aestronglyMeasurable_const hXzero
  have hy0 (i : Fin d) : condExp m P (fun ω => φ i (Y ω)) =ᵐ[P] (fun _ => 0) :=
    conditional_inner_centered (mΩ := mΩ) P m hm (fun _ => e i) Y
      (memLp_const _) hY aestronglyMeasurable_const hYzero
  have hprod (i : Fin d) : Integrable (fun ω => φ i (X ω) * φ i (Y ω)) P := by
    simpa [RCLike.inner_apply, mul_comm] using
      integrable_inner_of_memLp_two (mΩ := mΩ) P _ _ (hφX i) (hφY i)
  have hprod0 (i : Fin d) :
      (∫ ω, φ i (X ω) * φ i (Y ω) ∂P) = 0 := by
    apply scalar_conditional_zero_integral (mΩ := mΩ) m P hm _ (hprod i)
    filter_upwards [hind (φ i) (φ i) (hφ i) (hφ i) (hφX i) (hφY i),
      hx0 i, hy0 i] with ω hi hx hy
    rw [hi, hx, hy, zero_mul]
  have hexpand (x y : EuclideanSpace ℝ (Fin d)) :
      ⟪x, y⟫_ℝ = ∑ i : Fin d, φ i x * φ i y := by
    simp [φ, e, PiLp.inner_apply, EuclideanSpace.inner_single_left, RCLike.inner_apply,
      mul_comm]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => hprod i)]
  simp only [hprod0, Finset.sum_const_zero]

lemma averaged_cross_integral_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : ℕ} (P : @Measure Ω mΩ) (u v : Fin B → Ω → E)
    (hu : ∀ i, MemLp (u i) 2 P) (hv : ∀ j, MemLp (v j) 2 P)
    (hc : ∀ i j, (∫ ω, ⟪u i ω, v j ω⟫_ℝ ∂P) = 0) :
    (∫ ω, ⟪(B : ℝ)⁻¹ • ∑ i, u i ω, (B : ℝ)⁻¹ • ∑ j, v j ω⟫_ℝ ∂P) = 0 := by
  have hi (i j : Fin B) := integrable_inner_of_memLp_two P (u i) (v j) (hu i) (hv j)
  simp_rw [real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), hc]
  simp

lemma independent_worker_mean_second_moment {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (hn : 0 < n) (P : @Measure Ω mΩ)
    (z : Fin n → Ω → E) (variance : ℝ)
    (hz : ∀ i, MemLp (z i) 2 P)
    (hortho : ∀ i j, i ≠ j → (∫ ω, ⟪z i ω, z j ω⟫_ℝ ∂P) = 0)
    (hvar : ∀ i, (∫ ω, ‖z i ω‖ ^ 2 ∂P) ≤ variance) :
    (∫ ω, ‖workerMean (fun i => z i ω)‖ ^ 2 ∂P) ≤ variance / (n : ℝ) := by
  exact miniBatch_second_moment hn P z variance
    (fun i j => integrable_inner_of_memLp_two P _ _ (hz i) (hz j)) hortho hvar

end LongTails.Proofs.ProximalEf21IndependentMomentCalculus

namespace LongTails.Proofs.ProximalEf21IndependentRegularity

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21Regularity

variable {p : Params} {I : Instance p}

lemma initial_momentum_memLp (h : ProblemAssumptions p I)
    (O : OracleTemplate.Oracle (Query p) (Reply p) 4) (i : Fin p.workers) :
    MemLp (fun ω : Randomness p O => ω.1.1 i) 2 (executionMeasure p O) := by
  letI : IsProbabilityMeasure (executionMeasure p O) := by
    unfold executionMeasure
    infer_instance
  have hm : Measurable (fun z : InitialMemories p => z.1 i - gradient (I.f i) p.x0) := by
    fun_prop
  have he : MemLp (fun z : InitialMemories p => z.1 i - gradient (I.f i) p.x0) 2
      (p.initialLaw : Measure _) :=
    memLp_of_integrable_square (p.initialLaw : Measure _) hm.aestronglyMeasurable
      (h.momentumInitiallyIntegrable i)
  have hi := (h.momentumInitiallyIntegrable i).comp_fst (ν := (O.law : Measure (Tape O)))
  have he' : MemLp (fun ω : Randomness p O => ω.1.1 i - gradient (I.f i) p.x0) 2
      (executionMeasure p O) := by
    apply memLp_of_integrable_square (executionMeasure p O) (by fun_prop)
    exact hi
  have hsum := he'.add (memLp_const (gradient (I.f i) p.x0))
  have hfun :
      ((fun ω : Randomness p O => ω.1.1 i - gradient (I.f i) p.x0) +
        (fun _ : Randomness p O => gradient (I.f i) p.x0)) =
          (fun ω : Randomness p O => ω.1.1 i) := by
    funext ω
    exact sub_add_cancel _ _
  rw [hfun] at hsum
  exact hsum

lemma initial_compressed_memLp (h : ProblemAssumptions p I)
    (O : OracleTemplate.Oracle (Query p) (Reply p) 4) (i : Fin p.workers) :
    MemLp (fun ω : Randomness p O => ω.1.2 i) 2 (executionMeasure p O) := by
  letI : IsProbabilityMeasure (executionMeasure p O) := by
    unfold executionMeasure
    infer_instance
  have hi := (h.compressionInitiallyIntegrable i).comp_fst (ν := (O.law : Measure (Tape O)))
  have he : MemLp (fun ω : Randomness p O => ω.1.2 i - ω.1.1 i) 2
      (executionMeasure p O) := by
    apply memLp_of_integrable_square (executionMeasure p O) (by fun_prop)
    exact hi
  have hsum := he.add (initial_momentum_memLp h O i)
  have hfun :
      ((fun ω : Randomness p O => ω.1.2 i - ω.1.1 i) +
        (fun ω : Randomness p O => ω.1.1 i)) =
          (fun ω : Randomness p O => ω.1.2 i) := by
    funext ω
    exact sub_add_cancel _ _
  rw [hfun] at hsum
  exact hsum

end LongTails.Proofs.ProximalEf21IndependentRegularity
