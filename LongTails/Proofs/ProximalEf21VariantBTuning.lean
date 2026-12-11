import LongTails.Proofs.ProximalEf21Step
import LongTails.Setups.StochasticProximalEf21VariantB

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (T B ell)

variable {p : Params}

lemma horizon_pos (hp : spec.valid p) : 0 < T p := by
  have hL : 0 < p.L := hp.2.1
  have hR : 0 < p.R := hp.2.2.1
  have hε : 0 < p.ε := hp.2.2.2.2.2.2.1
  apply Nat.ceil_pos.mpr
  positivity

private lemma scalar_rate {L R K z V g : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hz : 0 ≤ z)
    (hid : z ^ 2 * R ^ 2 = K ^ 3 * V)
    (h : (8 * L + z) * ((K + 1) / 2) ^ 2 * g ≤
      5 / 8 * (8 * L + z) ^ 2 * R ^ 2 + K * ((K + 1) / 2) ^ 2 * (11 / 2 * V)) :
    g * K ^ 2 ≤ (32 * L + 8 * z) * R ^ 2 := by
  have hp : 0 < 8 * L + z := by positivity
  have ht : K ^ 2 ≤ 4 * ((K + 1) / 2) ^ 2 := by linarith
  let t := ((K + 1) / 2) ^ 2
  let M := 8 * L + z
  have ht0 : 0 < t := by dsimp [t]; positivity
  apply (mul_le_mul_iff_of_pos_left (mul_pos hp ht0)).mp
  calc
    M * t * (g * K ^ 2) = M * t * g * K ^ 2 := by ring
    _ ≤ (5 / 8 * M ^ 2 * R ^ 2 + K * t * (11 / 2 * V)) * K ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg K)
    _ = 5 / 8 * M ^ 2 * R ^ 2 * K ^ 2 + 11 / 2 * t * (K ^ 3 * V) := by ring
    _ ≤ 5 / 8 * M ^ 2 * R ^ 2 * (4 * t) + 11 / 2 * t * (K ^ 3 * V) :=
      add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl
    _ = (5 / 2 * M ^ 2 + 11 / 2 * z ^ 2) * R ^ 2 * t := by rw [← hid]; ring
    _ ≤ M * (32 * L + 8 * z) * R ^ 2 * t := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp [M]
      nlinarith only [sq_nonneg L, mul_nonneg hL.le hz]
    _ = M * t * ((32 * L + 8 * z) * R ^ 2) := by ring

lemma rate_bound (hp : spec.valid p) {g : ℝ}
    (h : ell p * (((T p : ℝ) + 1) / 2) ^ 2 * g ≤
      5 / 8 * ell p ^ 2 * p.R ^ 2 +
        (T p : ℝ) * (((T p : ℝ) + 1) / 2) ^ 2 *
          (11 / 2 * ((p.workers : ℝ)⁻¹ * (p.σ ^ 2 / (B p : ℝ))))) :
    g ≤ 32 * p.L * p.R ^ 2 / (T p : ℝ) ^ 2 +
      8 * p.σ * p.R / Real.sqrt ((p.workers : ℝ) * B p * T p) := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hL : 0 < p.L := hp.2.1
  have hR : 0 < p.R := hp.2.2.1
  have hσ : 0 ≤ p.σ := hp.2.2.2.1
  have hK : (0 : ℝ) < T p := by exact_mod_cast horizon_pos hp
  have hb : 1 ≤ B p := le_max_left _ _
  have hB : (0 : ℝ) < B p := by exact_mod_cast hb
  let z := p.σ * (T p : ℝ) * Real.sqrt (T p) / (p.R * Real.sqrt ((p.workers : ℝ) * B p))
  have hid : z ^ 2 * p.R ^ 2 = (T p : ℝ) ^ 3 *
      ((p.workers : ℝ)⁻¹ * (p.σ ^ 2 / (B p : ℝ))) := by
    unfold z
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK.le,
      Real.sq_sqrt (mul_pos hn hB).le]
    field_simp
  apply (mul_le_mul_iff_of_pos_right (pow_pos hK 2)).mp
  refine (scalar_rate hL hK (by unfold z; positivity) hid h).trans_eq ?_
  rw [Real.sqrt_mul (mul_pos hn hB).le]
  unfold z
  field_simp
  linear_combination 8 * p.σ * (T p : ℝ) * Real.sq_sqrt hK.le

lemma tuned_accuracy (hp : spec.valid p) :
    32 * p.L * p.R ^ 2 / (T p : ℝ) ^ 2 +
      8 * p.σ * p.R / Real.sqrt ((p.workers : ℝ) * B p * T p) ≤ p.ε := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hL : 0 < p.L := hp.2.1
  have hR : 0 < p.R := hp.2.2.1
  have hε : 0 < p.ε := hp.2.2.2.2.2.2.1
  have hK : (0 : ℝ) < T p := by exact_mod_cast horizon_pos hp
  have hb : 1 ≤ B p := le_max_left _ _
  have hB : (0 : ℝ) < B p := by exact_mod_cast hb
  have hKlow : 8 * Real.sqrt (p.L * p.R ^ 2 / p.ε) ≤ (T p : ℝ) := Nat.le_ceil _
  have hKsq := pow_le_pow_left₀ (by positivity) hKlow 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at hKsq
  have hdet : 64 * p.L * p.R ^ 2 ≤ (T p : ℝ) ^ 2 * p.ε := by
    linarith only [(div_le_iff₀ hε).mp hKsq]
  have hBlow :
      256 * p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * T p * p.ε ^ 2) ≤ (B p : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact Nat.cast_le.mpr (le_max_right _ _)
  have hnoise := (div_le_iff₀ (by positivity)).mp hBlow
  have hd : 32 * p.L * p.R ^ 2 / (T p : ℝ) ^ 2 ≤ p.ε / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hdet]
  have hs : 8 * p.σ * p.R / Real.sqrt ((p.workers : ℝ) * B p * T p) ≤ p.ε / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (p.ε / 2), Real.sq_sqrt (by positivity)]
    linarith only [hnoise]
  linarith only [hd, hs]

lemma sample_calls_le (hp : spec.valid p) :
    (T p : ℝ) * B p ≤ (T p : ℝ) + 256 * p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * p.ε ^ 2) := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hε : 0 < p.ε := hp.2.2.2.2.2.2.1
  have hK : (0 : ℝ) < T p := by exact_mod_cast horizon_pos hp
  let a := 256 * p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * T p * p.ε ^ 2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : (B p : ℝ) ≤ a + 1 := by
    change ((max 1 ⌈a⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_left ha) (Nat.ceil_lt_add_one ha).le
  refine (mul_le_mul_of_nonneg_left hb hK.le).trans_eq ?_
  unfold a
  field_simp
  ring

end LongTails.Proofs.ProximalEf21VariantB
