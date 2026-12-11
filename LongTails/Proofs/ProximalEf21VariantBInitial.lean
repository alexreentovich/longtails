import LongTails.Proofs.ProximalEf21VariantBEnergy

open OracleTemplate MeasureTheory
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (t ell)
open LongTails.Proofs.ProximalEf21Averages

variable {p : Params} {I : Instance p}

private lemma initial_coeff_bound (hp : spec.valid p) :
    coeff p 0 * p.H ≤ p.L * p.R ^ 2 := by
  have hL := hp.2.1
  have hR := hp.2.2.1
  have hH := hp.2.2.2.2.2.2.2.2
  have hLR : 0 < p.L * p.R ^ 2 := by positivity
  simp only [coeff, ↓reduceIte, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (coeff_bounds hp 0).2.2).trans ?_
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_add, mul_one, mul_div_cancel₀ _ hLR.ne']
  exact le_add_of_nonneg_left hLR.le

private lemma initial_scalar_bound (hp : spec.valid p) (hg : ProblemAssumptions p I) :
    ell p * (ell p / 2 * ‖p.x0 - I.xstar‖ ^ 2) +
      coeff p 0 / 4 * (2 * initialCompressionError p + 2 * initialMomentumError I) ≤
    5 / 8 * ell p ^ 2 * p.R ^ 2 := by
  have hL := hp.2.1
  have hgap : 0 ≤ initialGap I := base_gap_nonneg hg _ hg.initialFinite
  have hb : 8192 * (initialGap I + p.L * p.R ^ 2 +
      (initialCompressionError p + initialMomentumError I) / p.L) ≤ p.H :=
    hg.initializationBound
  have hm : (initialCompressionError p + initialMomentumError I) / p.L ≤ p.H / 8192 := by
    linarith only [hb, hgap, show 0 ≤ p.L * p.R ^ 2 by positivity]
  have hw : 2 * initialCompressionError p + 2 * initialMomentumError I ≤ p.L * p.H / 4096 := by
    linarith only [(div_le_iff₀ hL).mp hm]
  have hc := (coeff_bounds hp 0).1
  have hv := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ coeff p 0 / 4)
  have hh := mul_le_mul_of_nonneg_right (initial_coeff_bound hp) hL.le
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg.distance 2)
    (sq_nonneg (ell p))
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (ell_lower hp) 2) (sq_nonneg p.R)
  linarith only [hv, hh, hr, he, show 0 ≤ p.L ^ 2 * p.R ^ 2 by positivity]

private lemma initial_rms_bound (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (c : ℝ) (hc : 0 ≤ c) :
    (∫ z : InitialMemories p, c + coeff p 0 / 4 *
      rmsSq (fun i => z.2 i - gradient (I.f i) p.x0) ∂(p.initialLaw : Measure _)) ≤
      c + coeff p 0 / 4 * (2 * initialCompressionError p + 2 * initialMomentumError I) := by
  let P := (p.initialLaw : Measure (InitialMemories p))
  let v (z : InitialMemories p) (i : Fin p.workers) := z.2 i - z.1 i
  let w (z : InitialMemories p) (i : Fin p.workers) := z.1 i - gradient (I.f i) p.x0
  have hv : Integrable (fun z => rmsSq (v z)) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hg.compressionInitiallyIntegrable i)).const_mul _
  have hw : Integrable (fun z => rmsSq (w z)) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hg.momentumInitiallyIntegrable i)).const_mul _
  have hv' : (∫ z, rmsSq (v z) ∂P) = initialCompressionError p := by
    rw [show (fun z => rmsSq (v z)) = (fun z => (p.workers : ℝ)⁻¹ * ∑ i, ‖v z i‖ ^ 2) from rfl,
      integral_const_mul, integral_finsetSum _ (fun i _ => hg.compressionInitiallyIntegrable i)]
    rfl
  have hw' : (∫ z, rmsSq (w z) ∂P) = initialMomentumError I := by
    rw [show (fun z => rmsSq (w z)) = (fun z => (p.workers : ℝ)⁻¹ * ∑ i, ‖w z i‖ ^ 2) from rfl,
      integral_const_mul, integral_finsetSum _ (fun i _ => hg.momentumInitiallyIntegrable i)]
    rfl
  have hcoeff := (coeff_bounds hp 0).1
  have hi : Integrable (fun z => coeff p 0 / 4 * (2 * rmsSq (v z) + 2 * rmsSq (w z))) P :=
    ((hv.const_mul 2).add (hw.const_mul 2)).const_mul (coeff p 0 / 4)
  refine (integral_mono_of_nonneg ?_ ((integrable_const c).add hi) ?_).trans_eq ?_
  · filter_upwards with z
    exact add_nonneg hc (mul_nonneg (by positivity) (rms_nonneg _))
  · filter_upwards with z
    refine add_le_add_right ?_ _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [v, w, sub_add_sub_cancel] using rms_sum_le (v z) (w z)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const c) hi, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add (hv.const_mul 2) (hw.const_mul 2),
      integral_const_mul, integral_const_mul, hv', hw']

lemma energy_initial (O : Oracle (Query p) (Reply p) 4) (hp : spec.valid p)
    (hg : ProblemAssumptions p I) :
    (∫ ω, energy I 0 (run O 0 ω) ∂(executionMeasure p O)) ≤
    5 / 8 * ell p ^ 2 * p.R ^ 2 := by
  let c := ell p * (ell p / 2 * ‖p.x0 - I.xstar‖ ^ 2)
  have hℓ : 0 < ell p := lt_of_lt_of_le (by have := hp.2.1; positivity) (ell_lower hp)
  have hc : 0 ≤ c := by unfold c; positivity
  have he := integral_fun_fst (μ := (p.initialLaw : Measure (InitialMemories p)))
    (ν := (O.law : Measure (Tape O)))
    (fun z : InitialMemories p => c + coeff p 0 / 4 *
      rmsSq (fun i => z.2 i - gradient (I.f i) p.x0))
  rw [probReal_univ, one_smul] at he
  refine le_trans (le_of_eq (Eq.trans ?_ he)) ((initial_rms_bound hp hg c hc).trans
    (initial_scalar_bound hp hg))
  apply integral_congr_ae
  filter_upwards with ω
  simp [run, energy, score, t, workerMean, rmsSq, tracking, c]

end LongTails.Proofs.ProximalEf21VariantB
