import LongTails.Proofs.ProximalEf21VariantBEnergy
import LongTails.Proofs.ProximalEf21VariantBMoments

open MeasureTheory OracleTemplate
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (t B ell depth)
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21AverageMoments
open LongTails.Proofs.ProximalEf21Regularity
open LongTails.Proofs.ProximalEf21MomentCalculus
open LongTails.Proofs.ProximalEf21SetupGeometry

variable {p : Params} {I : Instance p}
variable (O : Oracle (Query p) (Reply p) 4)
variable (hp : spec.valid p) (hg : ProblemAssumptions p I)
variable (ho : OracleAssumptions p I O)

private lemma rms_integrable (v : Randomness p O → WorkerVectors p)
    (hv : ∀ i, MemLp (fun ω => v ω i) 2 (executionMeasure p O)) :
    Integrable (fun ω => rmsSq (v ω)) (executionMeasure p O) :=
  (integrable_finsetSum Finset.univ (fun i _ => norm_square_integrable _ (hv i))).const_mul _

private lemma integral_rms (v : Randomness p O → WorkerVectors p)
    (hv : ∀ i, MemLp (fun ω => v ω i) 2 (executionMeasure p O)) :
    (∫ ω, rmsSq (v ω) ∂executionMeasure p O) =
      (p.workers : ℝ)⁻¹ * ∑ i, ∫ ω, ‖v ω i‖ ^ 2 ∂executionMeasure p O := by
  unfold rmsSq
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => norm_square_integrable _ (hv i))]

private lemma integrate_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b c d e f g : Ω → ℝ) (l w q s v : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) (he : Integrable e P) (hf : Integrable f P) (hg : Integrable g P)
    (h0 : (∫ ω, c ω ∂P) = 0) (h1 : (∫ ω, d ω ∂P) ≤ w * v)
    (h2 : (∫ ω, e ω ∂P) ≤ v) (h3 : (∫ ω, f ω ∂P) ≤ q * ∫ ω, g ω ∂P)
    (h : ∀ ω, a ω ≤ b ω - l * c ω + s * (2 * d ω + (7 / 2 * w) * e ω) +
        8 * (f ω - q * g ω)) :
    (∫ ω, a ω ∂P) ≤ (∫ ω, b ω ∂P) + s * (11 / 2 * (w * v)) := by
  have hi : Integrable (fun ω => b ω - l * c ω) P := hb.sub (hc.const_mul l)
  have hj : Integrable (fun ω => 2 * d ω + (7 / 2 * w) * e ω) P :=
    (hd.const_mul 2).add (he.const_mul (7 / 2 * w))
  have hk : Integrable (fun ω => f ω - q * g ω) P := hf.sub (hg.const_mul q)
  have hij : Integrable (fun ω => b ω - l * c ω + s * (2 * d ω + (7 / 2 * w) * e ω)) P :=
    hi.add (hj.const_mul s)
  refine (integral_mono ha (hij.add (hk.const_mul 8)) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hij (hk.const_mul 8),
    integral_add hi (hj.const_mul s), integral_sub hb (hc.const_mul l),
    integral_const_mul, h0, mul_zero, sub_zero, integral_const_mul,
    integral_add (hd.const_mul 2) (he.const_mul (7 / 2 * w)), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hf (hg.const_mul q), integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 7 / 2 * w)
  have hsum : 2 * (∫ ω, d ω ∂P) + 7 / 2 * w * (∫ ω, e ω ∂P) ≤ 11 / 2 * (w * v) := by
    linarith only [hm, h1]
  linarith only [mul_le_mul_of_nonneg_left hsum hs, h3]

include hp hg ho

lemma energy_integrable (k : ℕ) :
    Integrable (fun ω => energy I k (run O k ω)) (executionMeasure p O) := by
  have hr := regular O hp hg ho k
  have hu : MemLp (fun ω => (run O k ω).u - I.xstar) 2 (executionMeasure p O) :=
    hr.u_memLp.sub (memLp_const I.xstar)
  have he := workerMean_memLp (executionMeasure p O) (fun i ω => (run O k ω).e i) hr.e_memLp
  have hcross := integrable_inner_of_memLp_two (executionMeasure p O) _ _ he hu
  have ht := rms_integrable O (fun ω => tracking I (run O k ω))
    (fun i => (hr.h_memLp i).sub (gradient_memLp _ hg i hr.x_memLp))
  have hv := rms_integrable O (fun ω => (run O k ω).e) hr.e_memLp
  have hobj := (hr.gap_integrable.const_mul (score k)).add
    ((norm_square_integrable _ hu).const_mul (ell p / 2))
  exact (((hobj.sub hcross).const_mul (ell p)).add (hv.const_mul 5)).add
    ((ht.const_mul (t k ^ 2)).const_mul (coeff p k / 4))

private lemma rms_noise_bound (k : ℕ) :
    (∫ ω, rmsSq (noise I O k ω) ∂executionMeasure p O) ≤ p.σ ^ 2 / (B p : ℝ) := by
  have hn : (p.workers : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp.1
  rw [integral_rms O _ (noise_memLp O hp hg ho k)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => noise_variance O hp hg ho k i)) (by positivity : 0 ≤ (p.workers : ℝ)⁻¹)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

lemma energy_step (k : ℕ)
    (h : ∀ ω : Randomness p O,
      energy I (k+1) (run O (k+1) ω) ≤ energy I k (run O k ω) -
        (ell p * t k) * ⟪(run O k ω).u - I.xstar, workerMean (noise I O k ω)⟫_ℝ +
        t k ^ 2 * (2 * ‖workerMean (noise I O k ω)‖ ^ 2 +
          (7 / 2 * (p.workers : ℝ)⁻¹) * rmsSq (noise I O k ω)) +
        8 * (rmsSq (run O (k+1) ω).e -
          (1 - p.δ) ^ depth p k * rmsSq (fun i => t k •
            (target O k (run O k) ω i - (run O k ω).h i)))) :
    (∫ ω, energy I (k+1) (run O (k+1) ω) ∂executionMeasure p O) ≤
      (∫ ω, energy I k (run O k ω) ∂executionMeasure p O) +
        t k ^ 2 * (11 / 2 * ((p.workers : ℝ)⁻¹ * (p.σ ^ 2 / (B p : ℝ)))) := by
  let P := executionMeasure p O
  let z (ω : Randomness p O) (i : Fin p.workers) :=
    t k • (target O k (run O k) ω i - (run O k ω).h i)
  have hr := regular O hp hg ho k
  have hr' := regular O hp hg ho (k + 1)
  have hz (i : Fin p.workers) : MemLp (fun ω => z ω i) 2 P :=
    ((hr.target_memLp i).sub (hr.h_memLp i)).const_smul (t k)
  have hζ := mean_noise_memLp O hp hg ho k
  have hu : MemLp (fun ω => (run O k ω).u - I.xstar) 2 P :=
    hr.u_memLp.sub (memLp_const I.xstar)
  refine integrate_energy P (fun ω => energy I (k+1) (run O (k+1) ω))
    (fun ω => energy I k (run O k ω))
    (fun ω => ⟪(run O k ω).u - I.xstar, workerMean (noise I O k ω)⟫_ℝ)
    (fun ω => ‖workerMean (noise I O k ω)‖ ^ 2)
    (fun ω => rmsSq (noise I O k ω)) (fun ω => rmsSq (run O (k+1) ω).e)
    (fun ω => rmsSq (z ω)) (ell p * t k) (p.workers : ℝ)⁻¹
    ((1 - p.δ) ^ depth p k) (t k ^ 2) (p.σ ^ 2 / (B p : ℝ)) (by positivity) (sq_nonneg _)
    (energy_integrable O hp hg ho (k+1)) (energy_integrable O hp hg ho k)
    (integrable_inner_of_memLp_two P _ _ hu hζ) (norm_square_integrable P hζ)
    (rms_integrable O _ (noise_memLp O hp hg ho k))
    (rms_integrable O _ hr'.e_memLp) (rms_integrable O z hz)
    (noise_centered O hp hg ho k) ?_ (rms_noise_bound O hp hg ho k) ?_ h
  · rw [inv_mul_eq_div]
    exact mean_noise_variance O hp hg ho k
  · unfold P
    rw [integral_rms O _ hr'.e_memLp, integral_rms O z hz, mul_left_comm ((1 - p.δ) ^ depth p k),
      Finset.mul_sum _ _ ((1 - p.δ) ^ depth p k)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => scaled_compression O hp hg ho k i)) (by positivity)

end LongTails.Proofs.ProximalEf21VariantB
