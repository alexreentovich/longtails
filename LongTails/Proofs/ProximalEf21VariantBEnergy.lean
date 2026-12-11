import LongTails.Proofs.ProximalEf21VariantBStep
import LongTails.Proofs.ProximalEf21VariantBTrace

open scoped BigOperators InnerProductSpace RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (T B D D0 depth t ell)
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21WeightedErrors

variable {p : Params} {I : Instance p}

def rmsSq {n : ℕ} {E : Type*} [NormedAddCommGroup E] (v : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2

def coeff (p : Params) (k : ℕ) : ℝ :=
  (p.workers : ℝ)⁻¹ * if k = 0 then 1 / (1 + p.H / (p.L * p.R ^ 2)) else 1

def score (k : ℕ) : ℝ := if k = 0 then 0 else (((k : ℝ) + 1) / 2) ^ 2

def tracking (I : Instance p) (s : Node p) : WorkerVectors p :=
  fun i => s.h i - gradient (I.f i) s.x

def energy (I : Instance p) (k : ℕ) (s : Node p) : ℝ :=
  ell p * (score k * (finiteObjective I s.x - finiteObjective I I.xstar) +
    ell p / 2 * ‖s.u - I.xstar‖ ^ 2 - ⟪workerMean s.e, s.u - I.xstar⟫_ℝ) +
  5 * rmsSq s.e + coeff p k / 4 * (t k ^ 2 * rmsSq (tracking I s))

lemma ell_lower (hp : spec.valid p) : 8 * p.L ≤ ell p := by
  have hs := hp.2.2.2.1
  have hr := hp.2.2.1
  unfold ell
  exact le_add_of_nonneg_right (by positivity)

lemma coeff_bounds (hp : spec.valid p) (k : ℕ) :
    0 ≤ coeff p k ∧ coeff p k ≤ (p.workers : ℝ)⁻¹ ∧ (p.workers : ℝ)⁻¹ ≤ 1 := by
  have hn : (1 : ℝ) ≤ p.workers := by exact_mod_cast hp.1
  have hL := hp.2.1
  have hR := hp.2.2.1
  have hH := hp.2.2.2.2.2.2.2.2
  have hl : (1 : ℝ) ≤ 1 + p.H / (p.L * p.R ^ 2) := le_add_of_nonneg_right (by positivity)
  refine ⟨?_, ?_, inv_le_one_of_one_le₀ hn⟩
  · unfold coeff
    split <;> positivity
  · unfold coeff
    split
    · exact mul_le_of_le_one_right (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ hl)
    · exact le_of_eq (mul_one _)

private lemma geometric {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd1 : d ≤ 1) :
    (1 - d) ^ ⌈Real.log a / d⌉₊ ≤ 1 / a := by
  have he : 1 - d ≤ Real.exp (-d) := by linarith only [Real.add_one_le_exp (-d)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hd1) he _).trans ?_
  rw [← Real.exp_nat_mul, mul_comm]
  exact ProximalEf21Schedule.ceiling_exponential_decay hd ha

lemma effective_contraction (hp : spec.valid p) (k : ℕ) :
    (1 - p.δ) ^ depth p k ≤ coeff p k / 64 := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hL := hp.2.1
  have hR := hp.2.2.1
  have hH := hp.2.2.2.2.2.2.2.2
  have hd := hp.2.2.2.2.1
  have hd1 := hp.2.2.2.2.2.1
  have h1 : (1 - p.δ) ^ D p ≤ 1 / (64 * p.workers) :=
    geometric (by positivity) hd hd1
  have h2 : (1 - p.δ) ^ D0 p ≤ 1 / (1 + p.H / (p.L * p.R ^ 2)) :=
    geometric (by positivity) hd hd1
  unfold depth coeff
  rw [pow_add]
  split
  · refine (mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hd1) _) (by positivity)).trans_eq ?_
    ring
  · rw [pow_zero, mul_one, mul_one]
    exact h1.trans_eq (by ring)

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

omit [InnerProductSpace ℝ E] in
lemma rms_nonneg (v : Fin n → E) : 0 ≤ rmsSq v := by
  unfold rmsSq
  positivity

lemma mean_sq (hn : 0 < n) (v : Fin n → E) : ‖workerMean v‖ ^ 2 ≤ rmsSq v := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [workerMean, rmsSq, inv_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn'] using
    weighted_cauchy_schwarz_mean hn (fun _ => (1 : ℝ)) (fun _ => one_pos) v

lemma rms_sum_le (v w : Fin n → E) :
    rmsSq (fun i => v i + w i) ≤ 2 * rmsSq v + 2 * rmsSq w := by
  unfold rmsSq
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => square_two (v i) (w i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq (by ring)

lemma rms_smul (a : ℝ) (v : Fin n → E) :
    rmsSq (fun i => a • v i) = a ^ 2 * rmsSq v := by
  simp only [rmsSq, square_smul, ← Finset.mul_sum]
  ring

lemma rms_four (v w z r : Fin n → E) :
    rmsSq (fun i => v i + w i + (z i + r i)) ≤
    4 * (rmsSq v + rmsSq w + rmsSq z + rmsSq r) := by
  linarith only [rms_sum_le (fun i => v i + w i) (fun i => z i + r i),
    rms_sum_le v w, rms_sum_le z r]

lemma rms_split (v w z r : Fin n → E) :
    rmsSq (fun i => v i + (w i + (z i + r i))) ≤
    2 * rmsSq v + 4 * rmsSq w + 8 * rmsSq z + 8 * rmsSq r := by
  linarith only [rms_sum_le v (fun i => w i + (z i + r i)),
    rms_sum_le w (fun i => z i + r i), rms_sum_le z r]

end Vectors

lemma t_ge (k : ℕ) : 1 ≤ t k := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) k]

lemma score_step (k : ℕ) : score (k+1) = t k ^ 2 ∧ t k * (t k - 1) ≤ score k := by
  constructor
  · simp only [score, t, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  · unfold score t
    split
    · subst k; norm_num
    · apply sub_nonneg.mp
      convert (by norm_num : (0:ℝ) ≤ 1 / 4) using 1
      ring

lemma energy_lower (hp : spec.valid p) (I : Instance p) (k : ℕ) (s : Node p) :
    ell p * score k * (finiteObjective I s.x - finiteObjective I I.xstar) ≤ energy I k s := by
  have hℓ : 0 < ell p := lt_of_lt_of_le (by have := hp.2.1; positivity) (ell_lower hp)
  have h := mul_le_mul_of_nonneg_left (inner_young (ell p) hℓ (s.u - I.xstar) (workerMean s.e)) hℓ.le
  rw [real_inner_comm, mul_add, ← mul_assoc (ell p) (1 / (2 * ell p))] at h
  rw [show ell p * (1 / (2 * ell p)) = 1/2 by field_simp] at h
  have hc := (coeff_bounds hp k).1
  have htr := rms_nonneg (tracking I s)
  have ht : 0 ≤ coeff p k / 4 * (t k ^ 2 * rmsSq (tracking I s)) := by positivity
  unfold energy
  linarith only [h, ht, mean_sq hp.1 s.e, rms_nonneg s.e]

end LongTails.Proofs.ProximalEf21VariantB
