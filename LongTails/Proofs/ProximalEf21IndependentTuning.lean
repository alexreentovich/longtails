import LongTails.Proofs.ProximalEf21Tuning
import LongTails.Setups.StochasticProximalEf21Independent
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentCountedBudget

open LongTails.Proofs.ProximalEf21Schedule

abbrev mu := ProximalEf21CountedBudget.mu
abbrev lastStage := ProximalEf21CountedBudget.lastStage

noncomputable def gamma (L R σ δ : ℝ) (s : ℕ) : ℝ :=
  if 0 < σ then
    min (δ / (1572864 * L))
      (R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) / σ)
  else δ / (1572864 * L)

noncomputable def batches (n : ℕ) (L R σ δ : ℝ) (s : ℕ) : ℕ :=
  max 1 ⌈gamma L R σ δ s * σ ^ 2 / ((n : ℝ) * mu L s * R ^ 2)⌉₊

noncomputable def length (L R σ δ H : ℝ) (s : ℕ) : ℕ :=
  if s = 0 then
    ⌈512 / (mu L 0 * gamma L R σ δ 0) *
      Real.log (2 + 2 * H / (8192 * mu L 0 * R ^ 2))⌉₊
  else ⌈512 * Real.log 16 / (mu L s * gamma L R σ δ s)⌉₊

noncomputable def samples (n : ℕ) (L R σ δ H ε : ℝ) : ℕ :=
  ∑ s ∈ Finset.range (lastStage L R ε + 1),
    batches n L R σ δ s * length L R σ δ H s

noncomputable def rounds (L R σ δ H ε : ℝ) : ℕ :=
  ∑ s ∈ Finset.range (lastStage L R ε + 1), length L R σ δ H s

noncomputable def sampleBudget (n : ℕ) (L R σ δ H ε : ℝ) : ℕ :=
  ⌈1152921504606846976 *
    (L * R ^ 2 / (δ * ε) + Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
      σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2) +
      (1 / δ + σ / (Real.sqrt δ * L * R) + σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) *
        Real.log (2 + H / (L * R ^ 2)))⌉₊

noncomputable def roundBudget (L R σ δ H ε : ℝ) : ℕ :=
  ⌈1152921504606846976 *
    (L * R ^ 2 / (δ * ε) + Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
      (1 / δ + σ / (Real.sqrt δ * L * R)) * Real.log (2 + H / (L * R ^ 2)))⌉₊

lemma mu_positive {L : ℝ} (hL : 0 < L) (s : ℕ) : 0 < mu L s :=
  ProximalEf21CountedBudget.mu_positive hL s

lemma mu_le_initial {L : ℝ} (hL : 0 < L) (s : ℕ) : mu L s ≤ 2 * L :=
  ProximalEf21CountedBudget.mu_le_initial hL s

lemma mu_dyadic (L : ℝ) (s : ℕ) : mu L s = 2 * mu L (s + 1) :=
  ProximalEf21CountedBudget.mu_dyadic L s

lemma mu_antitone {L : ℝ} (hL : 0 < L) : Antitone (mu L) := by
  intro s t hst
  unfold mu ProximalEf21CountedBudget.mu
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (by norm_num : (0 : ℝ) < 2) s)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hst)

lemma gamma_positive {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (s : ℕ) :
    0 < gamma L R σ δ s := by
  have hμ := mu_positive hL s
  unfold gamma
  split_ifs with hσ <;> positivity

lemma gamma_le_base {L R σ δ : ℝ} (s : ℕ) :
    gamma L R σ δ s ≤ δ / (1572864 * L) := by
  unfold gamma
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma gamma_le_model {L R σ δ : ℝ} (s : ℕ) :
    gamma L R σ δ s ≤ δ * (1 / (12288 * L)) / 128 := by
  convert gamma_le_base (L := L) (R := R) (σ := σ) (δ := δ) s using 1 <;> ring

lemma gamma_antitone {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) : Antitone (gamma L R σ δ) := by
  intro s t hst
  unfold gamma
  split_ifs with hσ
  · apply min_le_min_left
    apply div_le_div_of_nonneg_right _ hσ.le
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mu_antitone hL hst)) (by positivity)
  · exact le_rfl

lemma mu_step_small {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : ℕ) :
    mu L s * gamma L R σ δ s ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (gamma_le_base (L := L) (R := R)
    (σ := σ) (δ := δ) s) (mu_positive hL s).le
  exact h.trans (ProximalEf21CountedBudget.mu_step_small hL hδ hδ1 s)

lemma gamma_noise_cap {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ) (s : ℕ) :
    (gamma L R σ δ s) ^ 2 * σ ^ 2 ≤
      δ * mu L s * R ^ 2 / (1572864 * L) := by
  have hμ := mu_positive hL s
  by_cases hs : 0 < σ
  · have hg := gamma_positive (σ := σ) hL hR hδ s
    have hc : gamma L R σ δ s ≤
        R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) / σ := by
      simpa only [gamma, if_pos hs] using
        (min_le_right (δ / (1572864 * L))
          (R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) / σ))
    have hc' : gamma L R σ δ s * σ ≤
        R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) :=
      (le_div_iff₀ hs).mp hc
    have hsq := sq_le_sq₀ (mul_nonneg hg.le hs.le) (by positivity) |>.2 hc'
    simp only [mul_pow] at hsq
    rw [Real.sq_sqrt (by positivity : 0 ≤ δ / (1572864 * L)), Real.sq_sqrt hμ.le] at hsq
    convert hsq using 1 <;> ring
  · have hz : σ = 0 := le_antisymm (le_of_not_gt hs) hσ
    simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (show 0 ≤ δ * mu L s * R ^ 2 / (1572864 * L) by positivity)

lemma batches_positive (n : ℕ) (L R σ δ : ℝ) (s : ℕ) :
    0 < batches n L R σ δ s :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma batch_floor {n : ℕ} {L R σ δ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (s : ℕ) :
    gamma L R σ δ s * σ ^ 2 / ((n : ℝ) * batches n L R σ δ s) ≤
      mu L s * R ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ := mu_positive hL s
  have hB : (0 : ℝ) < batches n L R σ δ s := by
    exact_mod_cast batches_positive n L R σ δ s
  have hlo : gamma L R σ δ s * σ ^ 2 / ((n : ℝ) * mu L s * R ^ 2) ≤
      (batches n L R σ δ s : ℝ) := by
    have hnat : ⌈gamma L R σ δ s * σ ^ (2 : ℕ) /
        ((n : ℝ) * mu L s * R ^ (2 : ℕ))⌉₊ ≤ batches n L R σ δ s :=
      le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have h := (div_le_iff₀ (by positivity : 0 < (n : ℝ) * mu L s * R ^ 2)).mp hlo
  apply (div_le_iff₀ (mul_pos hnR hB)).2
  nlinarith only [h]

lemma positive_length_decay {L R σ δ H : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) {s : ℕ} (hs : s ≠ 0) :
    Real.exp (-mu L s * gamma L R σ δ s * (length L R σ δ H s : ℝ) / 512) ≤
      1 / 16 := by
  have hμ := mu_positive hL s
  have hg := gamma_positive (σ := σ) hL hR hδ s
  have hid : 512 * Real.log 16 / (mu L s * gamma L R σ δ s) =
      Real.log 16 / (mu L s * gamma L R σ δ s / 512) := by ring
  have h := ceiling_exponential_decay
    (show 0 < mu L s * gamma L R σ δ s / 512 by positivity)
    (by norm_num : (0 : ℝ) < 16)
  unfold length
  rw [if_neg hs, hid]
  convert h using 1 <;> congr 1 <;> ring

lemma initial_length_decay {L R σ δ H : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (hH : 0 ≤ H) :
    Real.exp (-mu L 0 * gamma L R σ δ 0 * (length L R σ δ H 0 : ℝ) / 512) * H ≤
      8192 * mu L 0 * R ^ 2 / 2 := by
  have hμ := mu_positive hL 0
  have hg := gamma_positive (σ := σ) hL hR hδ 0
  have ha : 0 < 2 + 2 * H / (8192 * mu L 0 * R ^ 2) := by positivity
  have hid : 512 / (mu L 0 * gamma L R σ δ 0) *
      Real.log (2 + 2 * H / (8192 * mu L 0 * R ^ 2)) =
      Real.log (2 + 2 * H / (8192 * mu L 0 * R ^ 2)) /
        (mu L 0 * gamma L R σ δ 0 / 512) := by ring
  have he := ceiling_exponential_decay
    (show 0 < mu L 0 * gamma L R σ δ 0 / 512 by positivity) ha
  have he' : Real.exp (-mu L 0 * gamma L R σ δ 0 *
      (length L R σ δ H 0 : ℝ) / 512) ≤
      1 / (2 + 2 * H / (8192 * mu L 0 * R ^ 2)) := by
    unfold length
    rw [if_pos rfl, hid]
    convert he using 1 <;> congr 1 <;> ring
  have hb := ProximalEf21ScalarCore.initialize_stage hH
    (show 0 < 8192 * mu L 0 * R ^ 2 by positivity)
  have hm := mul_le_mul_of_nonneg_right he' hH
  exact hm.trans (by simpa [one_div, div_eq_mul_inv, mul_comm] using hb)

noncomputable def effectiveDelta (L R σ δ : ℝ) (s : ℕ) : ℝ :=
  1572864 * L * gamma L R σ δ s

lemma effectiveDelta_positive {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (s : ℕ) :
    0 < effectiveDelta L R σ δ s := by
  have hg := gamma_positive (σ := σ) hL hR hδ s
  unfold effectiveDelta
  positivity

lemma effectiveDelta_le {L R σ δ : ℝ} (hL : 0 < L) (s : ℕ) :
    effectiveDelta L R σ δ s ≤ δ := by
  have h := mul_le_mul_of_nonneg_left
    (gamma_le_base (L := L) (R := R) (σ := σ) (δ := δ) s)
    (show 0 ≤ 1572864 * L by positivity)
  simpa only [effectiveDelta, mul_div_cancel₀ _ (by positivity : (1572864 : ℝ) * L ≠ 0)]
    using h

lemma effective_gamma {L R σ δ : ℝ} (hL : 0 < L) (s : ℕ) :
    ProximalEf21CountedBudget.gamma L (effectiveDelta L R σ δ s) =
      gamma L R σ δ s := by
  unfold ProximalEf21CountedBudget.gamma effectiveDelta
  field_simp [ne_of_gt hL]

lemma scaled_noise_square {n : ℕ} (hn : 0 < n) (σ : ℝ) :
    (σ / Real.sqrt (n : ℝ)) ^ 2 = σ ^ 2 / (n : ℝ) := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma batches_as_original {n : ℕ} {L R σ δ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (s : ℕ) :
    batches n L R σ δ s = ProximalEf21CountedBudget.batches
      L R (σ / Real.sqrt (n : ℝ)) (effectiveDelta L R σ δ s) s := by
  unfold batches ProximalEf21CountedBudget.batches
  rw [effective_gamma hL s, scaled_noise_square hn]
  congr 2
  ring

lemma length_as_original {L R σ δ H : ℝ} (hL : 0 < L) (s : ℕ) :
    length L R σ δ H s =
      ProximalEf21CountedBudget.length L R (effectiveDelta L R σ δ s) H s := by
  unfold length ProximalEf21CountedBudget.length
  rw [effective_gamma hL s]
  split_ifs with hs
  · subst s
    rfl
  · rfl

lemma initial_round_bound_effective {L R σ δ H : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H) :
    (length L R σ δ H 0 : ℝ) ≤
      1073741824 / effectiveDelta L R σ δ 0 * Real.log (2 + H / (L * R ^ 2)) := by
  rw [length_as_original hL]
  exact ProximalEf21CountedBudget.initial_round_bound hL hR
    (effectiveDelta_positive hL hR hδ 0) ((effectiveDelta_le hL 0).trans hδ1) hH

lemma initial_sample_bound_effective {n : ℕ} {L R σ δ H : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hH : 0 ≤ H) :
    (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) ≤
      1073741824 * (1 / effectiveDelta L R σ δ 0 +
        σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) * Real.log (2 + H / (L * R ^ 2)) := by
  rw [batches_as_original hn hL, length_as_original hL]
  have h := ProximalEf21CountedBudget.initial_sample_bound
    (σ := σ / Real.sqrt (n : ℝ)) (δ := effectiveDelta L R σ δ 0) hL hR
    (effectiveDelta_positive hL hR hδ 0) ((effectiveDelta_le hL 0).trans hδ1) hH
  rw [scaled_noise_square hn] at h
  convert h using 1 <;> ring

lemma reciprocal_effectiveDelta {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ) (s : ℕ) :
    1 / effectiveDelta L R σ δ s ≤
      1 / δ + σ / (R * Real.sqrt δ * Real.sqrt (L * mu L s)) := by
  have hμ := mu_positive hL s
  have hsL := Real.sqrt_pos.2 hL
  have hsδ := Real.sqrt_pos.2 hδ
  have hsμ := Real.sqrt_pos.2 hμ
  have hsC : 0 < Real.sqrt (1572864 : ℝ) := by positivity
  have hC : 1 ≤ Real.sqrt (1572864 : ℝ) := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hid : 1572864 * L * Real.sqrt (δ / (1572864 * L)) =
      Real.sqrt (1572864 : ℝ) * Real.sqrt L * Real.sqrt δ := by
    rw [Real.sqrt_div hδ.le, Real.sqrt_mul (by norm_num)]
    field_simp [ne_of_gt hsC, ne_of_gt hsL]
    ring_nf
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1572864), Real.sq_sqrt hL.le]
    ring
  by_cases hs : 0 < σ
  · unfold effectiveDelta gamma
    rw [if_pos hs]
    by_cases hmin : δ / (1572864 * L) ≤
        R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) / σ
    · rw [min_eq_left hmin]
      have heq : 1572864 * L * (δ / (1572864 * L)) = δ := by
        field_simp [ne_of_gt hL]
      rw [heq]
      have hz : 0 ≤ σ / (R * Real.sqrt δ * Real.sqrt (L * mu L s)) := by positivity
      linarith
    · rw [min_eq_right (le_of_not_ge hmin)]
      have heq : 1572864 * L *
          (R * Real.sqrt (δ / (1572864 * L)) * Real.sqrt (mu L s) / σ) =
          Real.sqrt (1572864 : ℝ) *
            (R * Real.sqrt δ * Real.sqrt (L * mu L s)) / σ := by
        rw [Real.sqrt_mul hL.le]
        calc
          _ = (1572864 * L * Real.sqrt (δ / (1572864 * L))) *
              R * Real.sqrt (mu L s) / σ := by ring
          _ = _ := by rw [hid]; ring
      rw [heq, one_div_div]
      have hden : R * Real.sqrt δ * Real.sqrt (L * mu L s) ≤
          Real.sqrt (1572864 : ℝ) * (R * Real.sqrt δ * Real.sqrt (L * mu L s)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (by positivity :
          0 ≤ R * Real.sqrt δ * Real.sqrt (L * mu L s))
      have hb := div_le_div_of_nonneg_left hσ (by positivity :
        0 < R * Real.sqrt δ * Real.sqrt (L * mu L s)) hden
      linarith [show 0 ≤ 1 / δ by positivity]
  · have hz : σ = 0 := le_antisymm (le_of_not_gt hs) hσ
    have heq : effectiveDelta L R σ δ s = δ := by
      simp only [effectiveDelta, gamma, if_neg hs]
      field_simp [ne_of_gt hL]
    rw [heq, hz]
    simp

lemma reciprocal_effectiveDelta_zero {L R σ δ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ) :
    1 / effectiveDelta L R σ δ 0 ≤ 1 / δ + σ / (Real.sqrt δ * L * R) := by
  have h := reciprocal_effectiveDelta hL hR hσ hδ 0
  have hμ0 : mu L 0 = 2 * L := by simp [mu, ProximalEf21CountedBudget.mu]
  have hs : L ≤ Real.sqrt (L * mu L 0) := by
    apply Real.le_sqrt_of_sq_le
    rw [hμ0]
    nlinarith [sq_nonneg L]
  have hden := mul_le_mul_of_nonneg_left hs (show 0 ≤ R * Real.sqrt δ by positivity)
  have hb := div_le_div_of_nonneg_left hσ (by positivity : 0 < R * Real.sqrt δ * L) hden
  exact h.trans (by convert add_le_add_left hb (1 / δ) using 1 <;> ring)


lemma positive_sample_bound {n : ℕ} {L R σ δ H : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {s : ℕ} (hs : s ≠ 0) :
    (batches n L R σ δ s : ℝ) * (length L R σ δ H s : ℝ) ≤
      (512 * Real.log 16 + 1) *
        (1 / (gamma L R σ δ s * mu L s) +
          σ ^ 2 / ((n : ℝ) * (mu L s) ^ 2 * R ^ 2)) := by
  have h := ProximalEf21Schedule.single_stage_sample_bound
    (σ := σ / Real.sqrt (n : ℝ)) (γ := gamma L R σ δ s) (mu_positive hL s)
    (gamma_positive hL hR hδ s) hR (mu_step_small hL hR hδ hδ1 s)
  rw [batches_as_original hn hL s, length_as_original hL s]
  simpa only [ProximalEf21CountedBudget.batches, ProximalEf21CountedBudget.length,
    if_neg hs, effective_gamma hL s, scaled_noise_square hn, div_div, mul_assoc] using h

lemma exact_round_sum_bound {L R σ δ H ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (rounds L R σ δ H ε : ℝ) ≤ (length L R σ δ H 0 : ℝ) +
      (512 * Real.log 16 + 1) *
        (2 / (gamma L R σ δ (lastStage L R ε) * mu L (lastStage L R ε))) := by
  have hγ := gamma_positive (σ := σ) hL hR hδ (lastStage L R ε)
  have hC : 0 ≤ 512 * Real.log 16 + 1 := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
    linarith
  have hpoint : ∀ s, s ≤ lastStage L R ε → (length L R σ δ H s : ℝ) ≤
      (if s = 0 then (length L R σ δ H 0 : ℝ) else 0) +
      (512 * Real.log 16 + 1) / (mu L s * gamma L R σ δ (lastStage L R ε)) := by
    intro s hst
    by_cases hs : s = 0
    · subst s
      have hμ := mu_positive hL 0
      have hh : 0 ≤ (512 * Real.log 16 + 1) /
          (mu L 0 * gamma L R σ δ (lastStage L R ε)) := by positivity
      simpa using
        (le_add_of_nonneg_right hh : (length L R σ δ H 0 : ℝ) ≤ _)
    · have hμ := mu_positive hL s
      have hg := gamma_positive (σ := σ) hL hR hδ s
      have hp : (length L R σ δ H s : ℝ) ≤
          (512 * Real.log 16 + 1) / (mu L s * gamma L R σ δ s) := by
        simpa only [length, if_neg hs] using
          positive_stage_length_bound hμ hg (mu_step_small hL hR hδ hδ1 s)
      have hd := mul_le_mul_of_nonneg_left
        (gamma_antitone (σ := σ) (δ := δ) hL hR hst) hμ.le
      have hc := div_le_div_of_nonneg_left hC (mul_pos hμ hγ) hd
      simpa only [if_neg hs, zero_add] using hp.trans hc
  have hs := Finset.sum_le_sum (fun s (hs : s ∈ Finset.range (lastStage L R ε + 1)) =>
    hpoint s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  have hz : (∑ s ∈ Finset.range (lastStage L R ε + 1),
      if s = 0 then (length L R σ δ H 0 : ℝ) else 0) = length L R σ δ H 0 := by simp
  have hsum := (dyadic_inverse_sums hL (lastStage L R ε)).1
  change (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / mu L s) ≤
    2 / mu L (lastStage L R ε) at hsum
  have hscaled := mul_le_mul_of_nonneg_left hsum (show
    0 ≤ (512 * Real.log 16 + 1) / gamma L R σ δ (lastStage L R ε) by positivity)
  have hid (s : ℕ) :
      (512 * Real.log 16 + 1) / (mu L s * gamma L R σ δ (lastStage L R ε)) =
      ((512 * Real.log 16 + 1) / gamma L R σ δ (lastStage L R ε)) *
        (1 / mu L s) := by ring
  simp_rw [hid] at hs
  rw [Finset.sum_add_distrib, hz, ← Finset.mul_sum] at hs
  have hcount : (rounds L R σ δ H ε : ℝ) =
      ∑ s ∈ Finset.range (lastStage L R ε + 1), (length L R σ δ H s : ℝ) := by
    simp [rounds, Nat.cast_sum]
  calc
    (rounds L R σ δ H ε : ℝ) =
        ∑ s ∈ Finset.range (lastStage L R ε + 1), (length L R σ δ H s : ℝ) := hcount
    _ ≤ (length L R σ δ H 0 : ℝ) +
        (512 * Real.log 16 + 1) / gamma L R σ δ (lastStage L R ε) *
          (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / mu L s) := hs
    _ ≤ (length L R σ δ H 0 : ℝ) +
        (512 * Real.log 16 + 1) / gamma L R σ δ (lastStage L R ε) *
          (2 / mu L (lastStage L R ε)) := add_le_add le_rfl hscaled
    _ = _ := by ring

lemma exact_sample_sum_bound {n : ℕ} {L R σ δ H ε : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (samples n L R σ δ H ε : ℝ) ≤
      (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) +
      (512 * Real.log 16 + 1) *
        (2 / (gamma L R σ δ (lastStage L R ε) * mu L (lastStage L R ε)) +
          4 * σ ^ 2 / (3 * (n : ℝ) * (mu L (lastStage L R ε)) ^ 2 * R ^ 2)) := by
  have hγ := gamma_positive (σ := σ) hL hR hδ (lastStage L R ε)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ 512 * Real.log 16 + 1 := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
    linarith
  have hpoint : ∀ s, s ≤ lastStage L R ε →
      (batches n L R σ δ s : ℝ) * (length L R σ δ H s : ℝ) ≤
      (if s = 0 then (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) else 0) +
      (512 * Real.log 16 + 1) *
        (1 / (gamma L R σ δ (lastStage L R ε) * mu L s) +
          σ ^ 2 / ((n : ℝ) * (mu L s) ^ 2 * R ^ 2)) := by
    intro s hst
    by_cases hs : s = 0
    · subst s
      have hμ := mu_positive hL 0
      have hh : 0 ≤ (512 * Real.log 16 + 1) *
          (1 / (gamma L R σ δ (lastStage L R ε) * mu L 0) +
            σ ^ 2 / ((n : ℝ) * (mu L 0) ^ 2 * R ^ 2)) := by positivity
      simpa using (le_add_of_nonneg_right hh :
        (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) ≤ _)
    · have hp := positive_sample_bound (σ := σ) (H := H) hn hL hR hδ hδ1 hs
      have hμ := mu_positive hL s
      have hd := mul_le_mul_of_nonneg_right
        (gamma_antitone (σ := σ) (δ := δ) hL hR hst) hμ.le
      have hc := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        (mul_pos hγ hμ) hd
      have hb := mul_le_mul_of_nonneg_left (add_le_add hc
        (le_refl (σ ^ 2 / ((n : ℝ) * (mu L s) ^ 2 * R ^ 2)))) hC
      simpa only [if_neg hs, zero_add] using hp.trans hb
  have hs := Finset.sum_le_sum (fun s (hs : s ∈ Finset.range (lastStage L R ε + 1)) =>
    hpoint s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  have hz : (∑ s ∈ Finset.range (lastStage L R ε + 1),
      if s = 0 then (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) else 0) =
      (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) := by simp
  obtain ⟨h1, h2⟩ := dyadic_inverse_sums hL (lastStage L R ε)
  change (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / mu L s) ≤
    2 / mu L (lastStage L R ε) at h1
  change (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / (mu L s) ^ 2) ≤
    4 / (3 * (mu L (lastStage L R ε)) ^ 2) at h2
  have h1s := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 1 / gamma L R σ δ (lastStage L R ε) by positivity)
  have h2s := mul_le_mul_of_nonneg_left h2 (show 0 ≤ σ ^ 2 / ((n : ℝ) * R ^ 2) by positivity)
  have hid (s : ℕ) :
      1 / (gamma L R σ δ (lastStage L R ε) * mu L s) +
        σ ^ 2 / ((n : ℝ) * (mu L s) ^ 2 * R ^ 2) =
      (1 / gamma L R σ δ (lastStage L R ε)) * (1 / mu L s) +
        (σ ^ 2 / ((n : ℝ) * R ^ 2)) * (1 / (mu L s) ^ 2) := by ring
  simp_rw [hid] at hs
  rw [Finset.sum_add_distrib, hz, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hcombined := mul_le_mul_of_nonneg_left (add_le_add h1s h2s) hC
  have hcount : (samples n L R σ δ H ε : ℝ) =
      ∑ s ∈ Finset.range (lastStage L R ε + 1),
        (batches n L R σ δ s : ℝ) * (length L R σ δ H s : ℝ) := by
    simp [samples, Nat.cast_sum, Nat.cast_mul]
  calc
    (samples n L R σ δ H ε : ℝ) = ∑ s ∈ Finset.range (lastStage L R ε + 1),
        (batches n L R σ δ s : ℝ) * (length L R σ δ H s : ℝ) := hcount
    _ ≤ (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) +
        (512 * Real.log 16 + 1) *
          ((1 / gamma L R σ δ (lastStage L R ε)) *
            (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / mu L s) +
              (σ ^ 2 / ((n : ℝ) * R ^ 2)) *
                (∑ s ∈ Finset.range (lastStage L R ε + 1), 1 / (mu L s) ^ 2)) := hs
    _ ≤ (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) +
        (512 * Real.log 16 + 1) *
          ((1 / gamma L R σ δ (lastStage L R ε)) * (2 / mu L (lastStage L R ε)) +
            (σ ^ 2 / ((n : ℝ) * R ^ 2)) *
              (4 / (3 * (mu L (lastStage L R ε)) ^ 2))) := add_le_add le_rfl hcombined
    _ = _ := by ring



lemma reciprocal_effectiveDelta_terminal {L R σ δ ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    1 / effectiveDelta L R σ δ (lastStage L R ε) ≤
      1 / δ + 256 * σ / (Real.sqrt δ * Real.sqrt L * Real.sqrt ε) := by
  have hμ := mu_positive hL (lastStage L R ε)
  have hlo := (ProximalEf21Schedule.terminal_regularization_bounds hL hR hε hεL).1.le
  change ε / (32768 * R ^ 2) ≤ mu L (lastStage L R ε) at hlo
  have hlo' := (div_le_iff₀ (by positivity : (0 : ℝ) < 32768 * R ^ 2)).mp hlo
  have hs : Real.sqrt ε ≤ 256 * R * Real.sqrt (mu L (lastStage L R ε)) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le]
    nlinarith only [hlo', hε]
  have hden : Real.sqrt δ * Real.sqrt L * Real.sqrt ε ≤
      256 * (R * Real.sqrt δ * Real.sqrt (L * mu L (lastStage L R ε))) := by
    have h := mul_le_mul_of_nonneg_left hs
      (by positivity : (0 : ℝ) ≤ Real.sqrt δ * Real.sqrt L)
    rw [Real.sqrt_mul hL.le]
    convert h using 1 <;> ring
  have hσterm : σ / (R * Real.sqrt δ * Real.sqrt (L * mu L (lastStage L R ε))) ≤
      256 * σ / (Real.sqrt δ * Real.sqrt L * Real.sqrt ε) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) <
        R * Real.sqrt δ * Real.sqrt (L * mu L (lastStage L R ε)))
      (by positivity : (0 : ℝ) < Real.sqrt δ * Real.sqrt L * Real.sqrt ε)).2
    have h := mul_le_mul_of_nonneg_left hden hσ
    nlinarith only [h]
  exact (reciprocal_effectiveDelta hL hR hσ hδ _).trans
    (add_le_add le_rfl hσterm)

lemma leading_base_cost_bound {L R σ δ ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    L * R ^ 2 / (effectiveDelta L R σ δ (lastStage L R ε) * ε) ≤
      L * R ^ 2 / (δ * ε) +
        256 * Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) := by
  have h := mul_le_mul_of_nonneg_right
    (reciprocal_effectiveDelta_terminal hL hR hσ hδ hε hεL)
    (by positivity : (0 : ℝ) ≤ L * R ^ 2 / ε)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hroot : L / (Real.sqrt δ * Real.sqrt L) = Real.sqrt (L / δ) := by
    rw [Real.sqrt_div hL.le]
    field_simp [ne_of_gt hsL, ne_of_gt hsδ]
    rw [Real.sq_sqrt hL.le]
  have hid :
      (1 / δ + 256 * σ / (Real.sqrt δ * Real.sqrt L * Real.sqrt ε)) * (L * R ^ 2 / ε) =
      L * R ^ 2 / (δ * ε) +
        256 * (L / (Real.sqrt δ * Real.sqrt L)) * σ * R ^ 2 / (ε * Real.sqrt ε) := by ring
  rw [hid, hroot] at h
  convert h using 1 <;> ring




lemma initial_round_bound {L R σ δ H : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hH : 0 ≤ H) :
    (length L R σ δ H 0 : ℝ) ≤
      1073741824 * (1 / δ + σ / (Real.sqrt δ * L * R)) *
        Real.log (2 + H / (L * R ^ 2)) := by
  have hi := initial_round_bound_effective (σ := σ) hL hR hδ hδ1 hH
  have hlog : 0 ≤ Real.log (2 + H / (L * R ^ 2)) := by
    apply Real.log_nonneg
    have hz : 0 ≤ H / (L * R ^ 2) := by positivity
    linarith
  have hrec := reciprocal_effectiveDelta_zero hL hR hσ hδ
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrec (by norm_num : (0 : ℝ) ≤ 1073741824)) hlog
  exact hi.trans (by simpa only [mul_one_div] using hb)

lemma initial_sample_bound {n : ℕ} {L R σ δ H : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hH : 0 ≤ H) :
    (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) ≤
      1073741824 * (1 / δ + σ / (Real.sqrt δ * L * R) +
        σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) *
          Real.log (2 + H / (L * R ^ 2)) := by
  have hi := initial_sample_bound_effective (σ := σ) hn hL hR hδ hδ1 hH
  have hlog : 0 ≤ Real.log (2 + H / (L * R ^ 2)) := by
    apply Real.log_nonneg
    have hz : 0 ≤ H / (L * R ^ 2) := by positivity
    linarith
  have hrec := add_le_add (reciprocal_effectiveDelta_zero hL hR hσ hδ)
    (le_refl (σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)))
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrec (by norm_num : (0 : ℝ) ≤ 1073741824)) hlog)


lemma leading_sample_cost_bound {n : ℕ} {L R σ δ ε : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    (512 * Real.log 16 + 1) *
      (2 / (gamma L R σ δ (lastStage L R ε) * mu L (lastStage L R ε)) +
        4 * σ ^ 2 / (3 * (n : ℝ) * (mu L (lastStage L R ε)) ^ 2 * R ^ 2)) ≤
      288230376151711744 *
        (L * R ^ 2 / (δ * ε) +
          Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
            σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := ProximalEf21CountedBudget.leading_cost_bound
    (σ := σ / Real.sqrt (n : ℝ))
    (δ := effectiveDelta L R σ δ (lastStage L R ε)) hL hR
    (effectiveDelta_positive hL hR hδ (lastStage L R ε)) hε hεL
  rw [effective_gamma hL (lastStage L R ε), scaled_noise_square hn] at hl
  have hl' : (512 * Real.log 16 + 1) *
      (2 / (gamma L R σ δ (lastStage L R ε) * mu L (lastStage L R ε)) +
        4 * σ ^ 2 / (3 * (n : ℝ) * (mu L (lastStage L R ε)) ^ 2 * R ^ 2)) ≤
      1125899906842624 *
        (L * R ^ 2 / (effectiveDelta L R σ δ (lastStage L R ε) * ε) +
          σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2)) := by
    convert hl using 1 <;> ring
  have hb := leading_base_cost_bound hL hR hσ hδ hε hεL
  have hc := mul_le_mul_of_nonneg_left (add_le_add hb
    (le_refl (σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2))))
      (by norm_num : (0 : ℝ) ≤ 1125899906842624)
  apply hl'.trans (hc.trans ?_)
  have ha : 0 ≤ L * R ^ 2 / (δ * ε) := by positivity
  have hv : 0 ≤ σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2) := by positivity
  have hca := mul_le_mul_of_nonneg_right
    (by norm_num : (1125899906842624 : ℝ) ≤ 288230376151711744) ha
  have hcv := mul_le_mul_of_nonneg_right
    (by norm_num : (1125899906842624 : ℝ) ≤ 288230376151711744) hv
  convert add_le_add (add_le_add hca (le_refl
    (288230376151711744 * (Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε))))) hcv
    using 1 <;> ring

lemma leading_round_cost_bound {L R σ δ ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    (512 * Real.log 16 + 1) *
      (2 / (gamma L R σ δ (lastStage L R ε) * mu L (lastStage L R ε))) ≤
      288230376151711744 *
        (L * R ^ 2 / (δ * ε) +
          Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε)) := by
  have hl := ProximalEf21CountedBudget.leading_cost_bound
    (σ := 0) (δ := effectiveDelta L R σ δ (lastStage L R ε)) hL hR
    (effectiveDelta_positive hL hR hδ (lastStage L R ε)) hε hεL
  rw [effective_gamma hL (lastStage L R ε)] at hl
  norm_num only [zero_pow, zero_mul, mul_zero, zero_div, add_zero] at hl
  have hb := leading_base_cost_bound hL hR hσ hδ hε hεL
  have hc := mul_le_mul_of_nonneg_left hb
    (by norm_num : (0 : ℝ) ≤ 1125899906842624)
  apply hl.trans (hc.trans ?_)
  have ha : 0 ≤ L * R ^ 2 / (δ * ε) := by positivity
  have hca := mul_le_mul_of_nonneg_right
    (by norm_num : (1125899906842624 : ℝ) ≤ 288230376151711744) ha
  convert add_le_add hca (le_refl
    (288230376151711744 * (Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε))))
    using 1 <;> ring

lemma counted_sample_budget {n : ℕ} {L R σ δ H ε : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    samples n L R σ δ H ε ≤ sampleBudget n L R σ δ H ε := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := exact_sample_sum_bound (σ := σ) (H := H) (ε := ε) hn hL hR hδ hδ1
  have hi := initial_sample_bound hn hL hR hσ hδ hδ1 hH
  have hl := leading_sample_cost_bound hn hL hR hσ hδ hε hεL
  have harg : 1 ≤ 2 + H / (L * R ^ 2) := by
    have hz : 0 ≤ H / (L * R ^ 2) := by positivity
    linarith only [hz]
  have hlog : 0 ≤ Real.log (2 + H / (L * R ^ 2)) := Real.log_nonneg harg
  have ha : 0 ≤ L * R ^ 2 / (δ * ε) +
      Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
        σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2) := by positivity
  have hb : 0 ≤ (1 / δ + σ / (Real.sqrt δ * L * R) +
      σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) * Real.log (2 + H / (L * R ^ 2)) := by positivity
  have ha' := mul_le_mul_of_nonneg_right
    (by norm_num : (288230376151711744 : ℝ) ≤ 1152921504606846976) ha
  have hb' := mul_le_mul_of_nonneg_right
    (by norm_num : (1073741824 : ℝ) ≤ 1152921504606846976) hb
  have hi' : (batches n L R σ δ 0 : ℝ) * (length L R σ δ H 0 : ℝ) ≤
      1073741824 * ((1 / δ + σ / (Real.sqrt δ * L * R) +
        σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) *
          Real.log (2 + H / (L * R ^ 2))) := by
    simpa only [mul_assoc] using hi
  have hcombined := hs.trans (add_le_add (hi'.trans hb') (hl.trans ha'))
  have hreal : (samples n L R σ δ H ε : ℝ) ≤
      1152921504606846976 * (L * R ^ 2 / (δ * ε) +
        Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
          σ ^ 2 * R ^ 2 / ((n : ℝ) * ε ^ 2) +
            (1 / δ + σ / (Real.sqrt δ * L * R) +
              σ ^ 2 / ((n : ℝ) * L ^ 2 * R ^ 2)) *
                Real.log (2 + H / (L * R ^ 2))) := by
    convert hcombined using 1 <;> ring
  have hc := hreal.trans (Nat.le_ceil _)
  exact_mod_cast hc

lemma counted_round_budget {L R σ δ H ε : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hH : 0 ≤ H) (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2) :
    rounds L R σ δ H ε ≤ roundBudget L R σ δ H ε := by
  have hs := exact_round_sum_bound (σ := σ) (H := H) (ε := ε) hL hR hδ hδ1
  have hi := initial_round_bound hL hR hσ hδ hδ1 hH
  have hl := leading_round_cost_bound hL hR hσ hδ hε hεL
  have harg : 1 ≤ 2 + H / (L * R ^ 2) := by
    have hz : 0 ≤ H / (L * R ^ 2) := by positivity
    linarith only [hz]
  have hlog : 0 ≤ Real.log (2 + H / (L * R ^ 2)) := Real.log_nonneg harg
  have ha : 0 ≤ L * R ^ 2 / (δ * ε) +
      Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) := by positivity
  have hb : 0 ≤ (1 / δ + σ / (Real.sqrt δ * L * R)) *
      Real.log (2 + H / (L * R ^ 2)) := by positivity
  have ha' := mul_le_mul_of_nonneg_right
    (by norm_num : (288230376151711744 : ℝ) ≤ 1152921504606846976) ha
  have hb' := mul_le_mul_of_nonneg_right
    (by norm_num : (1073741824 : ℝ) ≤ 1152921504606846976) hb
  have hi' : (length L R σ δ H 0 : ℝ) ≤
      1073741824 * ((1 / δ + σ / (Real.sqrt δ * L * R)) *
        Real.log (2 + H / (L * R ^ 2))) := by
    simpa only [mul_assoc] using hi
  have hcombined := hs.trans (add_le_add (hi'.trans hb') (hl.trans ha'))
  have hreal : (rounds L R σ δ H ε : ℝ) ≤
      1152921504606846976 * (L * R ^ 2 / (δ * ε) +
        Real.sqrt (L / δ) * σ * R ^ 2 / (ε * Real.sqrt ε) +
          (1 / δ + σ / (Real.sqrt δ * L * R)) * Real.log (2 + H / (L * R ^ 2))) := by
    convert hcombined using 1 <;> ring
  have hc := hreal.trans (Nat.le_ceil _)
  exact_mod_cast hc

end LongTails.Proofs.ProximalEf21IndependentCountedBudget
