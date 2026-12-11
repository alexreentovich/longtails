import LongTails.Proofs.ProximalEf21VariantBInitial
import LongTails.Proofs.ProximalEf21VariantBMoments
import LongTails.Proofs.ProximalEf21VariantBTuning

open OracleTemplate MeasureTheory

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (T B t ell)

variable {p : Params} {I : Instance p}

private lemma sum_recurrence (E : ℕ → ℝ) {A V : ℝ} (hV : 0 ≤ V)
    (h0 : E 0 ≤ A) (hrec : ∀ k, E (k + 1) ≤ E k + t k ^ 2 * V) (K : ℕ) :
    E K ≤ A + (K : ℝ) * (((K : ℝ) + 1) / 2) ^ 2 * V := by
  suffices ∀ n : ℕ, n ≤ K → E n ≤ A + (n : ℝ) * (((K : ℝ) + 1) / 2) ^ 2 * V from
    this K le_rfl
  intro n
  induction n with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have hcast : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
    have hw : t k ≤ ((K : ℝ) + 1) / 2 := by unfold t; linarith only [hcast]
    have ht := pow_le_pow_left₀ (zero_le_one.trans (t_ge k)) hw 2
    refine (hrec k).trans ((add_le_add (ih (Nat.le_of_succ_le hk))
      (mul_le_mul_of_nonneg_right ht hV)).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

lemma gap_of_recurrence (O : Oracle (Query p) (Reply p) 4)
    (hp : spec.valid p) (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O)
    (hint : ∀ k, Integrable (fun ω => energy I k (run O k ω)) (executionMeasure p O))
    (hrec : ∀ k, (∫ ω, energy I (k + 1) (run O (k + 1) ω) ∂executionMeasure p O) ≤
      (∫ ω, energy I k (run O k ω) ∂executionMeasure p O) +
      t k ^ 2 * (11 / 2 * ((p.workers : ℝ)⁻¹ * (p.σ ^ 2 / (B p : ℝ))))) :
    (∫ ω, finiteObjective I (run O (T p) ω).x - finiteObjective I I.xstar
      ∂executionMeasure p O) ≤
    32 * p.L * p.R ^ 2 / (T p : ℝ) ^ 2 +
      8 * p.σ * p.R / Real.sqrt ((p.workers : ℝ) * B p * T p) := by
  have hl := integral_mono
    ((regular O hp hg ho (T p)).gap_integrable.const_mul (ell p * score (T p)))
    (hint (T p)) (fun ω => energy_lower hp I (T p) (run O (T p) ω))
  rw [integral_const_mul, score, ite_eq_right (horizon_pos hp).ne'] at hl
  apply rate_bound hp
  refine hl.trans (sum_recurrence
    (fun k => ∫ ω, energy I k (run O k ω) ∂executionMeasure p O) ?_
    (energy_initial O hp hg) hrec (T p))
  positivity

end LongTails.Proofs.ProximalEf21VariantB
