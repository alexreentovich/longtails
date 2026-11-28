import LongTails.Algorithms.ProximalEf21IndependentHomotopy
import LongTails.Proofs.ProximalEf21IndependentBound
import LongTails.Proofs.ProximalEf21IndependentMoments
import LongTails.Proofs.ProximalEf21IndependentRun
import LongTails.Proofs.ProximalEf21IndependentStep
import LongTails.Proofs.ProximalEf21IndependentTuning
import LongTails.Template
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section HomotopyTrajectory_convergence

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

open LongTails.Proofs.ProximalEf21Averages

open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21ConvexAnalysis
open LongTails.Proofs.ProximalEf21StochasticContraction
open LongTails.Proofs.ProximalEf21TrajectoryGeometry
open LongTails.Proofs.ProximalEf21IndependentInnerTrajectory
open LongTails.Proofs.ProximalEf21Regularization
open LongTails.Proofs.ProximalEf21IndependentInitialization
open LongTails.Proofs.ProximalEf21ScalarCore
open LongTails.Proofs.ProximalEf21Schedule
open LongTails.Proofs.ProximalEf21IndependentCountedBudget

variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : ℕ} {L : ℝ}

namespace HomotopyTrajectory

variable (P : Measure Ω) [IsProbabilityMeasure P]
variable (G : ConvexCompositeGeometry (E := E) n L)
variable (x0 : E) {R σ δ H ε : ℝ}
variable (r : HomotopyTrajectory P G x0 R σ δ H)

lemma regularized_potential_congr {μ ν : ℝ}
    {hμ : 0 < μ} {hμL : μ ≤ 2 * L}
    {hν : 0 < ν} {hνL : ν ≤ 2 * L}
    (hμν : μ = ν) (τ γ δ : ℝ) (x : E) (m v : Fin n → E) :
    (G.regularized μ hμ hμL).independentPotential τ γ δ x m v =
      (G.regularized ν hν hνL).independentPotential τ γ δ x m v := by
  subst ν
  rfl

lemma actual_proximal_update (s t : ℕ) :
    ∀ᵐ ω ∂P, (r.run s).base.x (t + 1) ω =
      G.prox (gamma L R σ δ s) ((r.run s).base.x t ω -
        gamma L R σ δ s • workerMean (fun i => (r.run s).base.v t i ω)) :=
  (r.run s).base.proximal_update t

lemma actual_momentum_update (s t : ℕ) (i : Fin n) :
    ∀ᵐ ω ∂P, (r.run s).base.m (t + 1) i ω =
      (1 - mu L s * gamma L R σ δ s) • (r.run s).base.m t i ω +
      (mu L s * gamma L R σ δ s) •
        (G.grad i ((r.run s).base.x (t + 1) ω) +
          (mu L s) • ((r.run s).base.x (t + 1) ω - x0) + (r.run s).base.noise t i ω) := by
  filter_upwards [(r.run s).base.momentum_update t i] with ω hω
  rw [hω]
  congr 2
  change G.grad i ((r.run s).base.x (t + 1) ω) +
      (mu L s) • ((r.run s).base.x (t + 1) ω - G.xstar) +
      (mu L s) • (G.xstar - x0) + (r.run s).base.noise t i ω = _
  simp only [smul_sub]
  abel

lemma auxiliary_scale : (1 / (12288 * L) : ℝ) = 1 / (4096 * (3 * L)) := by ring

lemma execution_scale (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ) (s : ℕ) :
    0 < gamma L R σ δ s ∧
      gamma L R σ δ s ≤ δ * (1 / (12288 * L)) / 128 :=
  ⟨gamma_positive hL hR hδ s, gamma_le_model s⟩

lemma stage_potential_nonnegative (hR : 0 < R) (hδ : 0 < δ) (s t : ℕ) :
    0 ≤ ∫ ω, (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
      ((r.run s).base.x t ω) (fun i => (r.run s).base.m t i ω) (fun i => (r.run s).base.v t i ω) ∂P := by
  have hL : 0 < L := G.hL
  have hscale : mu L s * (1 / (12288 * L)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (mu_le_initial G.hL s)
      (show 0 ≤ 1 / (12288 * L) by positivity)
    have hid : 2 * L * (1 / (12288 * L)) = (1 / 6144 : ℝ) := by
      field_simp [ne_of_gt G.hL]
      <;> ring
    rw [hid] at h
    linarith
  apply integral_nonneg_of_ae
  filter_upwards [(r.run s).base.feasible t] with ω hx
  exact (stageGeometry G s).independentPotential_nonnegative (by positivity)
    (gamma_positive (σ := σ) G.hL hR hδ s).le hδ hscale _ hx _ _

lemma initial_error_integrable (i : Fin n) :
    Integrable (fun ω => ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2) P ∧
    Integrable (fun ω => ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2) P := by
  have hL : 0 < L := G.hL
  have hv := ((r.run 0).base.v_lp 0 i).sub ((r.run 0).base.m_lp 0 i)
  have hm := ((r.run 0).base.m_lp 0 i).sub (memLp_const (G.grad i x0))
  exact ⟨(memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv,
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm⟩

lemma initial_potential_le (hx0 : x0 ∈ G.domain) (hR : 0 < R) (hδ : 0 < δ)
    (hdistance : ‖x0 - G.xstar‖ ≤ R)
    (hH : 8192 * (G.gap x0 + L * R ^ 2 +
      ((n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂P) +
        (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2 ∂P)) / L) ≤ H) :
    (∫ ω, (stageGeometry G 0).independentPotential (1 / (12288 * L)) (gamma L R σ δ 0) δ
      ((r.run 0).base.x 0 ω) (fun i => (r.run 0).base.m 0 i ω) (fun i => (r.run 0).base.v 0 i ω) ∂P) ≤ H := by
  have hL : 0 < L := G.hL
  have hiV : Integrable
      (fun ω => (n : ℝ)⁻¹ * ∑ i, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2) P := by
    exact (integrable_finsetSum _ (fun i _ => (r.initial_error_integrable P G x0 i).1)).const_mul _
  have hiW : Integrable
      (fun ω => (n : ℝ)⁻¹ * ∑ i, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2) P := by
    exact (integrable_finsetSum _ (fun i _ => (r.initial_error_integrable P G x0 i).2)).const_mul _
  have hiR : Integrable (fun ω => 8192 * (G.gap x0 + L * R ^ 2 +
      ((n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2) +
        (n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2)) / L)) P := by
    exact ((integrable_const _).add ((hiV.add hiW).div_const L)).const_mul 8192
  have hbound := integral_mono_ae
    ((r.run 0).potential_integrable P (stageGeometry G 0) _ 0) hiR (by
      filter_upwards [r.initial_point] with ω hx
      rw [hx]
      have hμ0 : mu L 0 = 2 * L := by
        simp only [mu, ProximalEf21CountedBudget.mu, pow_zero, div_one]
      have hpot :
          (stageGeometry G 0).independentPotential (1 / (12288 * L)) (gamma L R σ δ 0) δ x0
            (fun i => (r.run 0).base.m 0 i ω) (fun i => (r.run 0).base.v 0 i ω) =
          (G.regularized (2 * L) (by positivity) (le_refl _)).independentPotential
            (1 / (12288 * L)) (gamma L R σ δ 0) δ x0
            (fun i => (r.run 0).base.m 0 i ω) (fun i => (r.run 0).base.v 0 i ω) :=
        regularized_potential_congr (G := G) hμ0 _ _ _ _ _ _
      exact hpot.le.trans
        (LongTails.Proofs.ProximalEf21IndependentInitialization.initial_potential_bound
          G (gamma_positive (σ := σ) G.hL hR hδ 0) hδ (gamma_le_model 0) x0 hx0 hR hdistance
          (fun i => (r.run 0).base.m 0 i ω) (fun i => (r.run 0).base.v 0 i ω)))
  have hIV : (∫ ω, (n : ℝ)⁻¹ * ∑ i,
      ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂P) =
      (n : ℝ)⁻¹ * ∑ i, ∫ ω, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂P := by
    rw [integral_const_mul, integral_finsetSum]
    intro i hi
    exact (r.initial_error_integrable P G x0 i).1
  have hIW : (∫ ω, (n : ℝ)⁻¹ * ∑ i,
      ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2 ∂P) =
      (n : ℝ)⁻¹ * ∑ i, ∫ ω, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2 ∂P := by
    rw [integral_const_mul, integral_finsetSum]
    intro i hi
    exact (r.initial_error_integrable P G x0 i).2
  have hiSum : Integrable (fun ω =>
      (n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2) +
        (n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2)) P :=
    hiV.add hiW
  rw [integral_const_mul,
    integral_add
      (f := fun _ : Ω => G.gap x0 + L * R ^ 2)
      (g := fun ω =>
        ((n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2) +
          (n : ℝ)⁻¹ * (∑ i, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2)) / L)
      (integrable_const _) (hiSum.div_const L),
    integral_const, integral_div,
    integral_add
      (f := fun ω => (n : ℝ)⁻¹ * ∑ i,
        ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2)
      (g := fun ω => (n : ℝ)⁻¹ * ∑ i,
        ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2) hiV hiW,
    hIV, hIW] at hbound
  simp only [probReal_univ, one_smul] at hbound
  exact hbound.trans hH

lemma within_stage (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdistance : ‖x0 - G.xstar‖ ≤ R) (s k : ℕ) :
    (∫ ω, (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
      ((r.run s).base.x k ω) (fun i => (r.run s).base.m k i ω) (fun i => (r.run s).base.v k i ω) ∂P) ≤
      Real.exp (-mu L s * gamma L R σ δ s * k / 512) *
        (∫ ω, (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
          ((r.run s).base.x 0 ω) (fun i => (r.run s).base.m 0 i ω) (fun i => (r.run s).base.v 0 i ω) ∂P) +
      4096 * mu L s * R ^ 2 := by
  have hL : 0 < L := G.hL
  obtain ⟨hγ, hγb⟩ := execution_scale G.hL hR hδ s
  have hμ : 0 < mu L s := mu_positive G.hL s
  have hB : (0 : ℝ) < batches n L R σ δ s := by exact_mod_cast batches_positive n L R σ δ s
  have hu := (r.run s).inner_contraction_unrolled P (stageGeometry G s) _
    hδ hδ1 (auxiliary_scale (L := L)) hγ hγb (by positivity) k
  have hb := regularization_offset_norm (mu_positive G.hL s).le x0 G.xstar hdistance
  have hb2 : ‖(mu L s) • (G.xstar - x0)‖ ^ 2 ≤ (mu L s) ^ 2 * R ^ 2 := by
    nlinarith [norm_nonneg ((mu L s) • (G.xstar - x0))]
  have hbs := mul_le_mul_of_nonneg_left hb2
    (show 0 ≤ 3072 / mu L s by positivity)
  have hbSimpl : 3072 / mu L s * ((mu L s) ^ 2 * R ^ 2) =
      3072 * mu L s * R ^ 2 := by
    field_simp [ne_of_gt (mu_positive G.hL s)]
    <;> ring
  rw [hbSimpl] at hbs
  have hnoise := scheduled_noise_floor G.hn G.hL hR hσ hδ hδ1 s
  have hbId : 3072 / mu L s * ‖(mu L s) • (G.xstar - x0)‖ ^ 2 =
      3072 * ‖(mu L s) • (G.xstar - x0)‖ ^ 2 / mu L s := by ring
  rw [hbId] at hbs
  linarith

lemma stage_transfer (hR : 0 < R) (hδ : 0 < δ) (s : ℕ) :
    (∫ ω, (stageGeometry G (s + 1)).independentPotential (1 / (12288 * L)) (gamma L R σ δ (s + 1)) δ
      ((r.run (s + 1)).base.x 0 ω) (fun i => (r.run (s + 1)).base.m 0 i ω)
      (fun i => (r.run (s + 1)).base.v 0 i ω) ∂P) ≤
      (15 / 7 : ℝ) *
        (∫ ω, (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
          ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω)
          (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
          (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω) ∂P) := by
  have hL : 0 < L := G.hL
  have hμ := mu_positive G.hL (s + 1)
  have h2μ : 2 * mu L (s + 1) ≤ 2 * L := by
    rw [← mu_dyadic]
    exact mu_le_initial G.hL s
  have hscale : (2 * mu L (s + 1)) * (1 / (12288 * L)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h2μ (show 0 ≤ 1 / (12288 * L) by positivity)
    have hi : 2 * L * (1 / (12288 * L)) = (1 / 6144 : ℝ) := by
      field_simp [ne_of_gt G.hL]
      <;> ring
    rw [hi] at h
    linarith
  have hm : ∀ᵐ ω ∂P, ∀ i,
      (r.run (s + 1)).base.m 0 i ω =
        (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω :=
    (ae_all_iff).mpr (r.transfer_m s)
  have hv : ∀ᵐ ω ∂P, ∀ i,
      (r.run (s + 1)).base.v 0 i ω =
        (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω :=
    (ae_all_iff).mpr (r.transfer_v s)
  have hpoint : ∀ᵐ ω ∂P,
      (stageGeometry G (s + 1)).independentPotential (1 / (12288 * L)) (gamma L R σ δ (s + 1)) δ
        ((r.run (s + 1)).base.x 0 ω) (fun i => (r.run (s + 1)).base.m 0 i ω)
        (fun i => (r.run (s + 1)).base.v 0 i ω) ≤
      (15 / 7 : ℝ) * (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
        ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω)
        (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
        (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω) := by
    filter_upwards [r.transfer_x s, hm, hv,
      (r.run s).base.feasible (ProximalEf21IndependentCountedBudget.length L R σ δ H s)] with ω hx hmω hvω hf
    rw [hx, funext hmω, funext hvω]
    have ht := G.regularized_independent_potential_transfer hμ h2μ (by positivity) hscale hδ
      (gamma_positive (σ := σ) G.hL hR hδ (s + 1)).le (gamma_antitone (σ := σ) G.hL hR (Nat.le_succ s))
      ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω) hf
      (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
      (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
    have hpot :
        (G.regularized (2 * mu L (s + 1)) (by positivity) h2μ).independentPotential
          (1 / (12288 * L)) (gamma L R σ δ s) δ
          ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω)
          (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
          (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω) =
        (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
          ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω)
          (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
          (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω) :=
      regularized_potential_congr (G := G) (mu_dyadic L s).symm _ _ _ _ _ _
    exact ht.trans (le_of_eq (congrArg (fun a : ℝ => (15 / 7 : ℝ) * a) hpot))
  have hi1 := (r.run (s + 1)).potential_integrable P (stageGeometry G (s + 1)) _ 0
  have hi0 := (r.run s).potential_integrable P (stageGeometry G s) _
    (ProximalEf21IndependentCountedBudget.length L R σ δ H s)
  have hi := integral_mono_ae hi1 (hi0.const_mul (15 / 7)) hpoint
  simpa only [integral_const_mul] using hi

lemma stage_invariant (hx0 : x0 ∈ G.domain) (hR : 0 < R)
    (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hHnonneg : 0 ≤ H)
    (hdistance : ‖x0 - G.xstar‖ ≤ R)
    (hH : 8192 * (G.gap x0 + L * R ^ 2 +
      ((n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂P) +
        (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2 ∂P)) / L) ≤ H) :
    ∀ s, (∫ ω, (stageGeometry G s).independentPotential (1 / (12288 * L)) (gamma L R σ δ s) δ
      ((r.run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω)
      (fun i => (r.run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω)
      (fun i => (r.run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω) ∂P) ≤
      8192 * mu L s * R ^ 2 := by
  have hL : 0 < L := G.hL
  intro s
  induction s with
  | zero =>
      have hi := r.initial_potential_le P G x0 hx0 hR hδ hdistance hH
      have hu := r.within_stage P G x0 hR hσ hδ hδ1 hdistance 0
        (ProximalEf21IndependentCountedBudget.length L R σ δ H 0)
      have hm := mul_le_mul_of_nonneg_left hi
        (Real.exp_pos (-mu L 0 * gamma L R σ δ 0 *
          (ProximalEf21IndependentCountedBudget.length L R σ δ H 0 : ℝ) / 512)).le
      have hd := initial_length_decay (σ := σ) G.hL hR hδ hHnonneg
      linarith
  | succ s ih =>
      have ht := r.stage_transfer P G x0 hR hδ s
      have hu := r.within_stage P G x0 hR hσ hδ hδ1 hdistance (s + 1)
        (ProximalEf21IndependentCountedBudget.length L R σ δ H (s + 1))
      have hd := positive_length_decay (R := R) (σ := σ) (H := H) G.hL hR hδ (Nat.succ_ne_zero s)
      have hnonneg := r.stage_potential_nonnegative P G x0 hR hδ (s + 1) 0
      have hd' := mul_le_mul_of_nonneg_right hd hnonneg
      have hμpos := mu_positive G.hL (s + 1)
      have hspos : 0 ≤ 8192 * mu L (s + 1) * R ^ 2 := by positivity
      have hscalar : 8192 * mu L s * R ^ 2 =
          2 * (8192 * mu L (s + 1) * R ^ 2) := by
        rw [mu_dyadic L s]
        ring
      rw [hscalar] at ih
      linarith only [ht, hu, hd', ih, hspos]

lemma expected_accuracy (hx0 : x0 ∈ G.domain) (hR : 0 < R)
    (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hHnonneg : 0 ≤ H)
    (hε : 0 < ε) (hεL : ε ≤ L * R ^ 2)
    (hdistance : ‖x0 - G.xstar‖ ≤ R)
    (hH : 8192 * (G.gap x0 + L * R ^ 2 +
      ((n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂P) +
        (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.m 0 i ω - G.grad i x0‖ ^ 2 ∂P)) / L) ≤ H) :
    Integrable (fun ω => G.gap (HomotopyTrajectory.output P G x0 r ε ω)) P ∧
    (∫ ω, G.gap (HomotopyTrajectory.output P G x0 r ε ω) ∂P) ≤ ε := by
  have hL : 0 < L := G.hL
  let s := lastStage L R ε
  let k := ProximalEf21IndependentCountedBudget.length L R σ δ H s
  have hμpos := mu_positive G.hL s
  have hreg (x : E) : (stageGeometry G s).gap x =
      G.gap x + mu L s / 2 * ‖x - G.xstar‖ ^ 2 :=
    G.regularized_gap (mu_positive G.hL s) (mu_le_initial G.hL s) x
  have hxlp := ((r.run s).base.x_lp k).sub (memLp_const G.xstar)
  have hsq := (memLp_two_iff_integrable_sq_norm hxlp.aestronglyMeasurable).mp hxlp
  have hgapint : Integrable (fun ω => G.gap ((r.run s).base.x k ω)) P := by
    have hid : (fun ω => G.gap ((r.run s).base.x k ω)) =
        (fun ω => (stageGeometry G s).gap ((r.run s).base.x k ω) -
          mu L s / 2 * ‖(r.run s).base.x k ω - G.xstar‖ ^ 2) := by
      funext ω
      rw [hreg]
      ring
    rw [hid]
    exact ((r.run s).base.gap_integrable k).sub (hsq.const_mul _)
  have hregularized := integral_mono_ae hgapint ((r.run s).base.gap_integrable k) (by
    filter_upwards [] with ω
    rw [hreg]
    have hn : 0 ≤ mu L s / 2 * ‖(r.run s).base.x k ω - G.xstar‖ ^ 2 := by positivity
    linarith)
  have hscale : mu L s * (1 / (12288 * L)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (mu_le_initial G.hL s)
      (show 0 ≤ 1 / (12288 * L) by positivity)
    have hid : 2 * L * (1 / (12288 * L)) = (1 / 6144 : ℝ) := by
      field_simp [ne_of_gt G.hL]
      <;> ring
    rw [hid] at h
    linarith
  have hcontrol := (r.run s).objective_control P (stageGeometry G s) _ (by positivity)
    (gamma_positive (σ := σ) G.hL hR hδ s).le hδ hscale k
  have hinv := r.stage_invariant P G x0 hx0 hR hσ hδ hδ1 hHnonneg hdistance hH s
  have hterminal := ProximalEf21Schedule.terminal_regularization_bounds G.hL hR hε hεL
  change ε / (32768 * R ^ 2) < mu L s ∧ mu L s ≤ ε / (16384 * R ^ 2) at hterminal
  have hfin := mul_le_mul_of_nonneg_right hterminal.2 (sq_nonneg R)
  have hid : ε / (16384 * R ^ 2) * R ^ 2 = ε / 16384 := by
    field_simp [ne_of_gt hR]
    <;> ring
  rw [hid] at hfin
  refine ⟨hgapint, ?_⟩
  change (∫ ω, G.gap ((r.run s).base.x k ω) ∂P) ≤ ε
  nlinarith only [hregularized, hcontrol, hinv, hfin, hε.le]

end HomotopyTrajectory

end LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

end

end HomotopyTrajectory_convergence


section ConstructedTrajectory_accuracy

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentConstructedTrajectory

open LongTails.Proofs.ProximalEf21AverageMoments

open LongTails.Proofs.ProximalEf21Averages

open OracleTemplate
open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21SetupGeometry
open LongTails.Proofs.ProximalEf21Regularity
open LongTails.Proofs.ProximalEf21IndependentRegularity
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21MomentCalculus
open LongTails.Proofs.ProximalEf21WeightedErrors
open LongTails.Proofs.ProximalEf21IndependentCountedBudget
open LongTails.Proofs.ProximalEf21Regularization
open LongTails.Proofs.ProximalEf21IndependentInnerTrajectory
open LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

variable {p : Params} {I : Instance p}
variable (O : Oracle (Query p) (Reply p) 4)

lemma constructed_accuracy (hp : spec.valid p) (hg : ProblemAssumptions p I)
    (ho : OracleAssumptions p I O) :
    Measurable (fun ω => (stageRun O (finalStage p) (stageLength p (finalStage p)) ω).x) ∧
    (∀ ω, I.ψ ((stageRun O (finalStage p) (stageLength p (finalStage p)) ω).x) ≠ ⊤) ∧
    Integrable (fun ω => finiteObjective I ((stageRun O (finalStage p)
      (stageLength p (finalStage p)) ω).x) - finiteObjective I I.xstar) (executionMeasure p O) ∧
    (∫ ω, finiteObjective I ((stageRun O (finalStage p)
      (stageLength p (finalStage p)) ω).x) - finiteObjective I I.xstar ∂(executionMeasure p O)) ≤ p.ε := by
  rcases hp with ⟨hn, hL, hR, hσ, hδ, hδ1, hε, hεL, hH⟩
  have hp : spec.valid p := ⟨hn, hL, hR, hσ, hδ, hδ1, hε, hεL, hH⟩
  let r := homotopyTrajectory O hp hg ho
  have he := initial_error_integrals O hp hg ho
  have hinit : 8192 * ((geometry hp hg).gap p.x0 + p.L * p.R ^ 2 +
      ((p.workers : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂(executionMeasure p O)) +
        (p.workers : ℝ)⁻¹ * (∑ i, ∫ ω, ‖(r.run 0).base.m 0 i ω - (geometry hp hg).grad i p.x0‖ ^ 2
          ∂(executionMeasure p O))) / p.L) ≤ p.H := by
    change 8192 * (initialGap I + p.L * p.R ^ 2 +
      ((p.workers : ℝ)⁻¹ * (∑ i, ∫ ω,
        ‖(r.run 0).base.v 0 i ω - (r.run 0).base.m 0 i ω‖ ^ 2 ∂(executionMeasure p O)) +
        (p.workers : ℝ)⁻¹ * (∑ i, ∫ ω,
          ‖(r.run 0).base.m 0 i ω - gradient (I.f i) p.x0‖ ^ 2
            ∂(executionMeasure p O))) / p.L) ≤ p.H
    rw [he.1, he.2]
    exact hg.initializationBound
  have ha := r.expected_accuracy (executionMeasure p O) (geometry hp hg) p.x0 hg.initialFinite
    hR hσ hδ hδ1 hH hε hεL hg.distance hinit
  have hr := stage_regular O hp hg ho (finalStage p) (stageLength p (finalStage p))
  have houtput (ω : Randomness p O) :
      HomotopyTrajectory.output (executionMeasure p O) (geometry hp hg) p.x0 r p.ε ω =
        (stageRun O (finalStage p) (stageLength p (finalStage p)) ω).x := by
    rfl
  have hgap :
      (fun ω : Randomness p O => (geometry hp hg).gap
        (HomotopyTrajectory.output (executionMeasure p O) (geometry hp hg) p.x0 r p.ε ω))
        =ᵐ[executionMeasure p O]
      (fun ω : Randomness p O => finiteObjective I
        ((stageRun O (finalStage p) (stageLength p (finalStage p)) ω).x) -
          finiteObjective I I.xstar) := by
    apply Filter.Eventually.of_forall
    intro ω
    exact (geometry_gap hp hg
      (HomotopyTrajectory.output (executionMeasure p O) (geometry hp hg) p.x0 r p.ε ω)).trans
        (congrArg (fun x : Point p => finiteObjective I x - finiteObjective I I.xstar)
          (houtput ω))
  refine ⟨measurable_global O hr.x_measurable, hr.feasible, ?_, ?_⟩
  · exact ha.1.congr hgap
  · calc
      (∫ ω, finiteObjective I ((stageRun O (finalStage p)
          (stageLength p (finalStage p)) ω).x) - finiteObjective I I.xstar
            ∂(executionMeasure p O)) =
          ∫ ω, (geometry hp hg).gap
            (HomotopyTrajectory.output (executionMeasure p O) (geometry hp hg) p.x0 r p.ε ω)
              ∂(executionMeasure p O) := integral_congr_ae hgap.symm
      _ ≤ p.ε := ha.2

end LongTails.Proofs.ProximalEf21IndependentConstructedTrajectory

end

end ConstructedTrajectory_accuracy


section StateMachine_success

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentStateMachine

open OracleTemplate
open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21IndependentConstructedTrajectory
open LongTails.Proofs.ProximalEf21WeightedErrors

variable {p : Params}
variable (O : Oracle (Query p) (Reply p) 4)

lemma trace_success (hp : spec.valid p) {I : Instance p}
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) :
    spec.successful p I (traceOutput O)
      ⟨executionMeasure p O, inferInstance⟩ := by
  have ha := constructed_accuracy O hp hg ho
  have he := funext (trace_output_eq O hp)
  rw [he]
  refine ⟨ha.1.prodMk measurable_const, Filter.Eventually.of_forall ha.2.1,
    ha.2.2.1, ha.2.2.2, ?_⟩
  exact Filter.Eventually.of_forall (fun _ => ⟨rfl, rfl, rfl⟩)

end LongTails.Proofs.ProximalEf21IndependentStateMachine

end

end StateMachine_success


section ProtocolBudget_success

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentProtocolBudget

open OracleTemplate
open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21IndependentConstructedTrajectory
open LongTails.Proofs.ProximalEf21IndependentStateMachine
open LongTails.Proofs.ProximalEf21IndependentBudgetBridge

variable {p : Params}
variable (O : Oracle (Query p) (Reply p) 4)

lemma trace_success_and_cost (hp : spec.valid p) {I : Instance p}
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) :
    spec.successful p I (traceOutput O) ⟨executionMeasure p O, inferInstance⟩ ∧
    samplesPerWorker p ≤ budget p 0 ∧
    iterationCount p ≤ budget p 1 ∧
    iterationCount p ≤ budget p 2 ∧
    budget p 3 = 0 := by
  exact ⟨trace_success O hp hg ho, oracle_budget_sufficient p hp⟩

end LongTails.Proofs.ProximalEf21IndependentProtocolBudget

end

end ProtocolBudget_success


section Execution_success

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentExecution

open OracleTemplate
open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21IndependentConstructedTrajectory
open LongTails.Proofs.ProximalEf21IndependentStateMachine
open LongTails.Proofs.ProximalEf21IndependentBudgetBridge
open LongTails.Proofs.ProximalEf21IndependentProtocolBudget

universe uQ uR uO

variable {p : Params}
variable (O : Oracle (Query p) (Reply p) 4)

lemma execute_success (hp : spec.valid p) {I : Instance p}
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) :
    spec.successful p I
      (fun ω : Randomness p O =>
        LongTails.Algorithms.ProximalEf21IndependentHomotopy.outputWithCounts
          p O (budget p) ω.1 ω.2)
      ⟨executionMeasure p O, inferInstance⟩ := by
  have houtput :
      (fun ω : Randomness p O =>
        LongTails.Algorithms.ProximalEf21IndependentHomotopy.outputWithCounts
          p O (budget p) ω.1 ω.2) = traceOutput O := by
    funext ω
    exact outputWithCounts_eq_traceOutput O hp ω
  rw [houtput]
  exact trace_success O hp hg ho

end LongTails.Proofs.ProximalEf21IndependentExecution

end

end Execution_success
