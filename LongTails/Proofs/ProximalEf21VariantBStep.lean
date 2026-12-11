import LongTails.Proofs.ProximalEf21Step
import LongTails.Setups.StochasticProximalEf21Independent

open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21ConvexAnalysis
open LongTails.Proofs.ProximalEf21SetupGeometry

variable {p : Public} {I : Instance p}

def Df (I : Instance p) (x y : Point p) : ℝ :=
  smoothObjective I x - smoothObjective I y -
    ⟪workerMean (fun i => gradient (I.f i) y), x - y⟫_ℝ

lemma Df_self (I : Instance p) (x : Point p) : Df I x x = 0 := by
  simp [Df]

lemma base_gap_nonneg (hg : ProblemAssumptions p I) (x : Point p) (hx : I.ψ x ≠ ⊤) :
    0 ≤ finiteObjective I x - finiteObjective I I.xstar :=
  sub_nonneg.mpr (finite_optimum hg x hx)

private lemma Df_average (I : Instance p) (x y : Point p) :
    Df I x y = (p.workers : ℝ)⁻¹ * ∑ i,
      (I.f i x - I.f i y - ⟪gradient (I.f i) y, x - y⟫_ℝ) := by
  unfold Df
  rw [workerMean, real_inner_smul_left, sum_inner,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub, mul_sub]
  rfl

lemma Df_nonneg (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (x y : Point p) : 0 ≤ Df I x y := by
  rw [Df_average]
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun i _ => ?_
  have hl : I.f i y + ⟪gradient (I.f i) y, x - y⟫_ℝ ≤ I.f i x :=
    (geometry hp hg).local_lower i y x
  linarith only [hl]

private lemma local_bound (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (i : Fin p.workers) : I.localL i ≤ (p.workers : ℝ) * p.L := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hm : (p.workers : ℝ)⁻¹ * ∑ j, I.localL j ≤ p.L := (geometry hp hg).mean_localL
  have hi : I.localL i ≤ ∑ j, I.localL j :=
    Finset.single_le_sum (fun j _ => hg.localNonnegative j) (Finset.mem_univ i)
  have hsm := mul_le_mul_of_nonneg_left hm hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hsm
  exact hi.trans hsm

lemma drift_le (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (x y : Point p) :
    (p.workers : ℝ)⁻¹ * ∑ i, ‖gradient (I.f i) y - gradient (I.f i) x‖ ^ 2 ≤
      2 * p.workers * p.L * Df I x y := by
  have hn : (0 : ℝ) < p.workers := by exact_mod_cast hp.1
  have hL : 0 < p.L := hp.2.1
  have hi (i : Fin p.workers) :
      ‖gradient (I.f i) y - gradient (I.f i) x‖ ^ 2 ≤
        2 * ((p.workers : ℝ) * p.L) *
          (I.f i x - I.f i y - ⟪gradient (I.f i) y, x - y⟫_ℝ) := by
    rw [norm_sub_rev]
    apply smooth_convex_interpolation (I.f i) (gradient (I.f i))
      (mul_pos hn hL) ((geometry hp hg).local_lower i) _ x y
    intro a b
    exact ((geometry hp hg).local_upper i a b).trans
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (local_bound hp hg i) (by norm_num)) (sq_nonneg _)))
  rw [Df_average, mul_assoc (2 : ℝ) (p.workers : ℝ) p.L, mul_left_comm,
    Finset.mul_sum _ _ (2 * ((p.workers : ℝ) * p.L))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i)
    (inv_nonneg.mpr hn.le)

lemma drift_smooth_le (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (x y : Point p) :
    (p.workers : ℝ)⁻¹ * ∑ i, ‖gradient (I.f i) y - gradient (I.f i) x‖ ^ 2 ≤
      p.L ^ 2 * ‖y - x‖ ^ 2 := by
  have hm : (p.workers : ℝ)⁻¹ * ∑ j, I.localL j ^ 2 ≤ p.L ^ 2 :=
    (geometry hp hg).rms_bound
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖y - x‖))
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hg.localSmooth i y x) 2

private lemma prox_comparison (hp : spec.valid p) (hg : ProblemAssumptions p I)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (y x' h z : Point p)
    (hx' : x' = I.prox (1 / ℓ) (y - (1 / ℓ) • h)) (hz : I.ψ z ≠ ⊤) :
    finiteObjective I x' - finiteObjective I z + Df I z y ≤
      ⟪workerMean (fun i => gradient (I.f i) y) - h, x' - z⟫_ℝ -
      ℓ * ⟪x' - y, x' - z⟫_ℝ + p.L / 2 * ‖x' - y‖ ^ 2 := by
  have ht : 0 < 1 / ℓ := by positivity
  have hsu : psiValue I x' + ⟪ℓ • (y - x') - h, z - x'⟫_ℝ ≤ psiValue I z := by
    let G := (geometry hp hg).regularized (2 * p.L) (by linarith [hp.2.1]) le_rfl
    have hsup := G.prox_support_step ht y h z hz
    rw [one_div, inv_inv] at hsup
    rw [hx', one_div]
    exact hsup
  have hm : (p.workers : ℝ)⁻¹ * ∑ i, I.localL i ≤ p.L := (geometry hp hg).mean_localL
  have hsm : smoothObjective I x' ≤ smoothObjective I y +
      ⟪workerMean (fun i => gradient (I.f i) y), x' - y⟫_ℝ +
      p.L / 2 * ‖x' - y‖ ^ 2 :=
    (average_upper hg hp.1 y x').trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hm (by norm_num)) (sq_nonneg _)))
  change smoothObjective I x' + psiValue I x' - (smoothObjective I z + psiValue I z) +
      Df I z y ≤ _
  unfold Df
  rw [show y - x' = -(x' - y) by abel, show z - x' = -(x' - z) by abel,
    inner_sub_left, real_inner_smul_left, inner_neg_left, inner_neg_right,
    inner_neg_right] at hsu
  have hsplit (g : Point p) :
      ⟪g, x' - y⟫_ℝ = ⟪g, x' - z⟫_ℝ + ⟪g, z - y⟫_ℝ := by
    rw [show x' - y = (x' - z) + (z - y) by abel, inner_add_right]
  rw [hsplit] at hsm
  rw [inner_sub_left]
  linarith only [hsu, hsm]

section Vectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma apg_displacement {t : ℝ} (ht : 1 ≤ t) (x u y x' u' : E)
    (hy : y = (1 - 1 / t) • x + (1 / t) • u)
    (hu' : u' = t • x' - (t - 1) • x) :
    t • (x' - y) = u' - u := by
  have ht0 : t ≠ 0 := by linarith
  have hyv : t • y = (t - 1) • x + u := by
    rw [hy, smul_add, smul_smul, smul_smul,
      show t * (1 - 1 / t) = t - 1 by field_simp,
      show t * (1 / t) = 1 by field_simp, one_smul]
  rw [hu', smul_sub, hyv]
  abel

private lemma apg_inner (t : ℝ) (x x' u' z v : E)
    (hu' : u' = t • x' - (t - 1) • x) :
    ⟪t • v, u' - z⟫_ℝ =
      t * (t - 1) * ⟪v, x' - x⟫_ℝ + t * ⟪v, x' - z⟫_ℝ := by
  have h : u' - z = (t - 1) • (x' - x) + (x' - z) := by rw [hu']; module
  rw [h, real_inner_smul_left, inner_add_right, real_inner_smul_right]
  ring

private lemma apg_feedback {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (u u' xstar e e' noise : E) :
    ⟪e' - e - t • noise, u' - xstar⟫_ℝ - ⟪e', u' - xstar⟫_ℝ ≤
      -⟪e, u - xstar⟫_ℝ - t * ⟪u - xstar, noise⟫_ℝ +
      ℓ / 4 * ‖u' - u‖ ^ 2 + 2 / ℓ * (‖e‖ ^ 2 + t ^ 2 * ‖noise‖ ^ 2) := by
  have ye := neg_inner_young (ℓ / 4) (by positivity) (u' - u) e
  have yn := neg_inner_young (ℓ / 4) (by positivity) (u' - u) (t • noise)
  have hcoef : (1 : ℝ) / (2 * (ℓ / 4)) = 2 / ℓ := by ring
  rw [hcoef, real_inner_comm e (u' - u)] at ye
  rw [hcoef, real_inner_smul_right, square_smul] at yn
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_comm (u' - xstar) noise,
    show u' - xstar = (u - xstar) + (u' - u) by abel,
    inner_add_right, inner_add_right, inner_add_left]
  linarith only [ye, yn]

end Vectors

lemma apg_step (hp : spec.valid p) (hg : ProblemAssumptions p I)
    {t ℓ : ℝ} (ht : 1 ≤ t) (hℓ : 4 * p.L ≤ ℓ)
    (x u y x' u' h e e' noise : Point p) (hx : I.ψ x ≠ ⊤)
    (hy : y = (1 - 1 / t) • x + (1 / t) • u)
    (hx' : x' = I.prox (1 / ℓ) (y - (1 / ℓ) • h))
    (hu' : u' = t • x' - (t - 1) • x)
    (he : t • (workerMean (fun i => gradient (I.f i) y) - h) = e' - e - t • noise) :
    t ^ 2 * (finiteObjective I x' - finiteObjective I I.xstar) +
        ℓ / 2 * ‖u' - I.xstar‖ ^ 2 - ⟪e', u' - I.xstar⟫_ℝ ≤
      t * (t - 1) * (finiteObjective I x - finiteObjective I I.xstar) +
        ℓ / 2 * ‖u - I.xstar‖ ^ 2 - ⟪e, u - I.xstar⟫_ℝ -
        t * (t - 1) * Df I x y - ℓ / 8 * ‖u' - u‖ ^ 2 -
        t * ⟪u - I.xstar, noise⟫_ℝ + 2 / ℓ * (‖e‖ ^ 2 + t ^ 2 * ‖noise‖ ^ 2) := by
  have hℓp : 0 < ℓ := by linarith only [hp.2.1, hℓ]
  have htp : 0 ≤ t := by linarith only [ht]
  have h1 := mul_le_mul_of_nonneg_left (prox_comparison hp hg hℓp y x' h x hx' hx)
    (mul_nonneg htp (sub_nonneg.mpr ht))
  have h2 := mul_le_mul_of_nonneg_left
    (prox_comparison hp hg hℓp y x' h I.xstar hx' hg.optimumFinite) htp
  have h3 := mul_nonneg htp (Df_nonneg hp hg I.xstar y)
  have hd := apg_displacement ht x u y x' u' hy hu'
  have hd2 : ‖u' - u‖ ^ 2 = t ^ 2 * ‖x' - y‖ ^ 2 := by rw [← hd, square_smul]
  have herr := apg_inner t x x' u' I.xstar
    (workerMean (fun i => gradient (I.f i) y) - h) hu'
  rw [he] at herr
  have hf := apg_feedback (t := t) hℓp u u' I.xstar e e' noise
  have hmov := apg_inner t x x' u' I.xstar (x' - y) hu'
  rw [hd] at hmov
  have hsq : ‖u - I.xstar‖ ^ 2 =
      ‖u' - I.xstar‖ ^ 2 - 2 * ⟪u' - u, u' - I.xstar⟫_ℝ + ‖u' - u‖ ^ 2 := by
    rw [show u - I.xstar = (u' - I.xstar) - (u' - u) by abel,
      square_sub, real_inner_comm (u' - I.xstar) (u' - u)]
  have hnum := mul_le_mul_of_nonneg_right hℓ (sq_nonneg ‖u' - u‖)
  linarith only [h1, h2, h3, herr, hf, hnum, congrArg (fun a : ℝ => ℓ * a) hmov,
    congrArg (fun a : ℝ => ℓ * a) hsq, congrArg (fun a : ℝ => p.L * a) hd2]

end LongTails.Proofs.ProximalEf21VariantB
