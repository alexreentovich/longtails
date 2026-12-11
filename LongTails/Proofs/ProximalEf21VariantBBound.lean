import LongTails.Proofs.ProximalEf21VariantBEnergy
import LongTails.Proofs.ProximalEf21VariantBMoments

open OracleTemplate
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (t ell depth)
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry

variable {p : Params} {I : Instance p}

private lemma memory_le {A A' E E' P N Y d j θ w r ℓ L : ℝ}
    (hP : P ≤ 2 * A + 4 * E + 8 * N + 8 * Y)
    (hA : A' ≤ 9 * (E + E' + N + L ^ 2 * j)) (hY : θ * Y ≤ 6 * L * d)
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (hP0 : 0 ≤ P) (hN : 0 ≤ N) (hY0 : 0 ≤ Y)
    (hd : 0 ≤ d) (hj : 0 ≤ j) (hw : 0 ≤ w) (hwθ : w ≤ θ) (hθ : θ ≤ 1)
    (hr : r ≤ w / 64) (hL : 0 < L) (hℓ : 8 * L ≤ ℓ) :
    2 * E + 5 * E' + θ / 4 * A' ≤
      5 * E + w / 4 * A + ℓ * d + ℓ ^ 2 / 8 * j + 7 / 2 * θ * N + 8 * (E' - r * P) := by
  have hm : 8 * r * P ≤ w / 4 * A + E / 2 + θ * N + 6 * L * d := by
    linarith only [mul_le_mul_of_nonneg_right hr hP0, mul_le_mul_of_nonneg_left hP hw,
      mul_le_mul_of_nonneg_right (hwθ.trans hθ) hE, mul_le_mul_of_nonneg_right hwθ hN,
      mul_le_mul_of_nonneg_right hwθ hY0, hY]
  have ha : θ / 4 * A' ≤ 9 / 4 * (E + E' + θ * N + L ^ 2 * j) := by
    linarith only [mul_le_mul_of_nonneg_left hA (hw.trans hwθ),
      mul_le_mul_of_nonneg_right hθ hE, mul_le_mul_of_nonneg_right hθ hE',
      mul_le_mul_of_nonneg_right hθ (mul_nonneg (sq_nonneg L) hj)]
  have hc : 9 / 4 * L ^ 2 ≤ ℓ ^ 2 / 8 := by
    linarith only [pow_le_pow_left₀ (by positivity) hℓ 2, sq_nonneg L]
  have hd' : 6 * L ≤ ℓ := by linarith only [hL, hℓ]
  linarith only [hm, ha, hE, hE', mul_nonneg (hw.trans hwθ) hN,
    mul_le_mul_of_nonneg_right hd' hd, mul_le_mul_of_nonneg_right hc hj]

private def variation (I : Instance p) (x z : Point p) : WorkerVectors p :=
  fun i => gradient (I.f i) z - gradient (I.f i) x

private lemma scaled_drift (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (k : ℕ) (s : Node p) (hz : k = 0 → s.u = s.x) :
    (p.workers : ℝ)⁻¹ * (t k ^ 2 * rmsSq (variation I s.x (y k s))) ≤
    6 * p.L * (t k * (t k - 1) * Df I s.x (y k s)) := by
  have hn : (p.workers : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have hL := hp.2.1
  have hd : t k ^ 2 * Df I s.x (y k s) ≤
      3 * (t k * (t k - 1) * Df I s.x (y k s)) := by
    by_cases h : k = 0
    · have hy : y k s = s.x := by simp [y, h, hz h, t]
      rw [hy, Df_self]
      simp
    · have ht : 3 / 2 ≤ t k := by
        unfold t
        have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        linarith
      have htt : t k ^ 2 ≤ 3 * (t k * (t k - 1)) := by nlinarith
      rw [← mul_assoc 3]
      exact mul_le_mul_of_nonneg_right htt (Df_nonneg hp hg _ _)
  calc
    _ ≤ (p.workers : ℝ)⁻¹ * (t k ^ 2 * (2 * p.workers * p.L * Df I s.x (y k s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (drift_le hp hg _ _) (sq_nonneg _))
        (by positivity)
    _ = 2 * p.L * (t k ^ 2 * Df I s.x (y k s)) := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hd hL.le]

private lemma before_compression (I : Instance p) (k : ℕ) (s : Node p)
    (b ξ : WorkerVectors p) (hξ : ∀ i, ξ i = b i - gradient (I.f i) (y k s)) :
    rmsSq (fun i => t k • (b i + (1 / t k) • s.e i - s.h i)) ≤
    2 * (t k ^ 2 * rmsSq (tracking I s)) + 4 * rmsSq s.e +
    8 * (t k ^ 2 * rmsSq ξ) + 8 * (t k ^ 2 * rmsSq (variation I s.x (y k s))) := by
  have ht : t k ≠ 0 := by linarith only [t_ge k]
  have eq : (fun i => t k • (b i + (1 / t k) • s.e i - s.h i)) =
      fun i => (-t k) • tracking I s i +
        (s.e i + (t k • ξ i + t k • variation I s.x (y k s) i)) := by
    funext i
    rw [smul_sub, smul_add, smul_smul, show t k * (1 / t k) = 1 by field_simp,
      one_smul, hξ, neg_smul]
    simp only [variation, tracking, smul_sub]
    abel
  rw [eq]
  have h := rms_split (fun i => (-t k) • tracking I s i) s.e
    (fun i => t k • ξ i) (fun i => t k • variation I s.x (y k s) i)
  rw [rms_smul (-t k), neg_sq, rms_smul (t k) ξ, rms_smul (t k) (variation _ _ _)] at h
  exact h

private lemma next_tracking (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (k : ℕ) (s s' : Node p) (b ξ : WorkerVectors p)
    (hξ : ∀ i, ξ i = b i - gradient (I.f i) (y k s))
    (hu : s'.u = t k • s'.x - (t k - 1) • s.x)
    (he : ∀ i, s'.e i = s.e i + t k • (b i - s'.h i)) :
    t (k+1) ^ 2 * rmsSq (tracking I s') ≤
    9 * (rmsSq s.e + rmsSq s'.e + t k ^ 2 * rmsSq ξ + p.L ^ 2 * ‖s'.u - s.u‖ ^ 2) := by
  have hratio : t (k+1) ^ 2 ≤ 9 / 4 * t k ^ 2 := by
    unfold t
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hv : t k ^ 2 * rmsSq (variation I s'.x (y k s)) ≤ p.L ^ 2 * ‖s'.u - s.u‖ ^ 2 := by
    rw [← apg_displacement (t_ge k) s.x s.u (y k s) s'.x s'.u rfl hu, square_smul, norm_sub_rev]
    rw [mul_left_comm (p.L ^ 2)]
    exact mul_le_mul_of_nonneg_left (drift_smooth_le hp hg _ _) (sq_nonneg _)
  have eq : (fun i => s.e i + (-1 : ℝ) • s'.e i +
      (t k • ξ i + t k • variation I s'.x (y k s) i)) =
      fun i => t k • tracking I s' i := by
    funext i
    simp only [he, hξ, neg_one_smul, variation, tracking, smul_sub]
    abel
  have h := rms_four s.e (fun i => (-1 : ℝ) • s'.e i)
    (fun i => t k • ξ i) (fun i => t k • variation I s'.x (y k s) i)
  rw [eq, rms_smul, rms_smul (-1 : ℝ) s'.e, rms_smul (t k) ξ,
    rms_smul (t k) (variation _ _ _)] at h
  linarith only [h, hv, mul_le_mul_of_nonneg_right hratio (rms_nonneg (tracking I s'))]

private lemma mean_error (I : Instance p) (k : ℕ) (s s' : Node p) (b ξ : WorkerVectors p)
    (hξ : ∀ i, ξ i = b i - gradient (I.f i) (y k s))
    (he : ∀ i, s'.e i = s.e i + t k • (b i - s'.h i)) :
    t k • (workerMean (fun i => gradient (I.f i) (y k s)) - workerMean s'.h) =
      workerMean s'.e - workerMean s.e - t k • workerMean ξ := by
  rw [funext he, funext hξ, workerMean_add, workerMean_smul, workerMean_sub, workerMean_sub,
    smul_sub, smul_sub, smul_sub]
  abel

set_option maxHeartbeats 1200000 in
private lemma one_step (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (k : ℕ) (s s' : Node p) (b ξ : WorkerVectors p)
    (hx : I.ψ s.x ≠ ⊤) (hz : k = 0 → s.u = s.x)
    (hξ : ∀ i, ξ i = b i - gradient (I.f i) (y k s))
    (hx' : s'.x = I.prox (1 / ell p) (y k s - (1 / ell p) • workerMean s'.h))
    (hu : s'.u = t k • s'.x - (t k - 1) • s.x)
    (he : ∀ i, s'.e i = s.e i + t k • (b i - s'.h i)) :
    energy I (k+1) s' ≤ energy I k s -
      (ell p * t k) * ⟪s.u - I.xstar, workerMean ξ⟫_ℝ +
      t k ^ 2 * (2 * ‖workerMean ξ‖ ^ 2 +
        (7 / 2 * (p.workers : ℝ)⁻¹) * rmsSq ξ) +
      8 * (rmsSq s'.e - (1 - p.δ) ^ depth p k *
        rmsSq (fun i => t k • (b i + (1 / t k) • s.e i - s.h i))) := by
  have hℓ := ell_pos hp
  have ht := t_ge k
  have hc := coeff_bounds hp k
  have hd := mul_nonneg (mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr ht))
    (Df_nonneg hp hg s.x (y k s))
  have hm := memory_le (before_compression I k s b ξ hξ)
    (next_tracking hp hg k s s' b ξ hξ hu he) (scaled_drift hp hg k s hz)
    (rms_nonneg _) (rms_nonneg _) (rms_nonneg _)
    (mul_nonneg (sq_nonneg _) (rms_nonneg _)) (mul_nonneg (sq_nonneg _) (rms_nonneg _))
    hd (sq_nonneg _) hc.1 hc.2.1 hc.2.2 (effective_contraction hp k) hp.2.1 (ell_lower hp)
  have hl : 4 * p.L ≤ ell p := by linarith only [hp.2.1, ell_lower hp]
  have ha := mul_le_mul_of_nonneg_left (apg_step hp hg ht hl s.x s.u (y k s)
    s'.x s'.u (workerMean s'.h) (workerMean s.e) (workerMean s'.e) (workerMean ξ)
    hx rfl hx' hu (mean_error I k s s' b ξ hξ he)) hℓ.le
  rw [mul_add (ell p) _ (2 / ell p * _), ← mul_assoc (ell p) (2 / ell p),
    show ell p * (2 / ell p) = 2 by field_simp] at ha
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (score_step k).2 (base_gap_nonneg hg s.x hx)) hℓ.le
  unfold energy
  rw [(score_step k).1, show coeff p (k + 1) = (p.workers : ℝ)⁻¹ by simp [coeff]]
  linarith only [hm, ha, hs, mean_sq hp.1 s.e]

lemma pointwise (O : Oracle (Query p) (Reply p) 4) (hp : spec.valid p)
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) (k : ℕ)
    (ω : Randomness p O) :
    energy I (k+1) (run O (k+1) ω) ≤ energy I k (run O k ω) -
      (ell p * t k) * ⟪(run O k ω).u - I.xstar, workerMean (noise I O k ω)⟫_ℝ +
      t k ^ 2 * (2 * ‖workerMean (noise I O k ω)‖ ^ 2 +
        (7 / 2 * (p.workers : ℝ)⁻¹) * rmsSq (noise I O k ω)) +
      8 * (rmsSq (run O (k+1) ω).e -
        (1 - p.δ) ^ depth p k * rmsSq (fun i => t k •
          (target O k (run O k) ω i - (run O k ω).h i))) := by
  refine one_step hp hg k (run O k ω) (run O (k+1) ω)
    (batch O k (run O k) ω) (noise I O k ω) ((regular O hp hg ho k).feasible ω)
    ?_ (fun _ => rfl) (prox_eq O hp ho k ω) ?_ ?_
  · rintro rfl
    rfl
  · rw [run]
    rfl
  · intro i
    rw [run]
    rfl

end LongTails.Proofs.ProximalEf21VariantB
