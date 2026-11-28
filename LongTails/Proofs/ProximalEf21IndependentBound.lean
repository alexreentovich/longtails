import LongTails.Proofs.ProximalEf21Bound
import LongTails.Proofs.ProximalEf21IndependentStep
import LongTails.Proofs.ProximalEf21IndependentTuning

/-!
# Independent-worker EF21: stochastic four-component contraction

The additional trajectory field is an integrated bound on the mean sampling
noise.  The concrete independent oracle construction proves this field; it is
not an assumption on convergence or on the compression-error average.
-/

open MeasureTheory
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentInnerTrajectory

open LongTails.Proofs.ProximalEf21AverageMoments
open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21WeightedErrors
open LongTails.Proofs.ProximalEf21MomentCalculus
open LongTails.Proofs.ProximalEf21StochasticContraction
open LongTails.Proofs.ProximalEf21TrajectoryGeometry
open LongTails.Proofs.ProximalEf21IndependentScalarCore

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : ℕ} {μ M τ γ δ variance : ℝ}

structure Trajectory (P : @Measure Ω mΩ) (G : InnerGeometry (E := E) n μ M)
    (τ γ δ variance : ℝ) (b : E) where
  base : ProximalEf21InnerTrajectory.Trajectory P G τ γ δ variance b
  mean_variance : ∀ t,
    (∫ ω, ‖workerMean (fun i => base.noise t i ω)‖ ^ 2 ∂P) ≤ variance / (n : ℝ)

namespace Trajectory

variable (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
variable (G : InnerGeometry (E := E) n μ M) (b : E)
variable (r : Trajectory P G τ γ δ variance b)

lemma U_integrable (t : ℕ) :
    Integrable (fun ω => G.U (fun i => r.base.m t i ω)) P := by
  have h := (r.base.m_mean_lp P G b t).sub (memLp_const (G.smoothGradient G.xstar))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma potential_integrable (t : ℕ) :
    Integrable (fun ω => G.independentPotential τ γ δ (r.base.x t ω)
      (fun i => r.base.m t i ω) (fun i => r.base.v t i ω)) P := by
  exact (((r.base.energy_integrable P G b t).add
    ((r.base.V_integrable P G b t).const_mul (128 * γ / (δ * τ * μ)))).add
    ((r.U_integrable P G b t).div_const (128 * M))).add
    ((r.base.W_integrable P G b t).const_mul (1536 * γ ^ 2 / (δ ^ 2 * τ)))

lemma integral_potential (t : ℕ) :
    (∫ ω, G.independentPotential τ γ δ (r.base.x t ω)
      (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) =
      (∫ ω, G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) ∂P) +
      128 * γ / (δ * τ * μ) *
        (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) +
      (∫ ω, G.U (fun i => r.base.m t i ω) ∂P) / (128 * M) +
      1536 * γ ^ 2 / (δ ^ 2 * τ) *
        (∫ ω, G.W (fun i => r.base.m t i ω) ∂P) := by
  unfold InnerGeometry.independentPotential
  rw [integral_add
    (f := fun ω => G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) +
      128 * γ / (δ * τ * μ) * G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) +
      G.U (fun i => r.base.m t i ω) / (128 * M))
    (g := fun ω => 1536 * γ ^ 2 / (δ ^ 2 * τ) * G.W (fun i => r.base.m t i ω))
    (((r.base.energy_integrable P G b t).add
      ((r.base.V_integrable P G b t).const_mul (128 * γ / (δ * τ * μ)))).add
      ((r.U_integrable P G b t).div_const (128 * M)))
    ((r.base.W_integrable P G b t).const_mul (1536 * γ ^ 2 / (δ ^ 2 * τ))),
    integral_add
      (f := fun ω => G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) +
        128 * γ / (δ * τ * μ) * G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω))
      (g := fun ω => G.U (fun i => r.base.m t i ω) / (128 * M))
      ((r.base.energy_integrable P G b t).add
        ((r.base.V_integrable P G b t).const_mul (128 * γ / (δ * τ * μ))))
      ((r.U_integrable P G b t).div_const (128 * M)),
    integral_add
      (f := fun ω => G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω))
      (g := fun ω => 128 * γ / (δ * τ * μ) *
        G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω))
      (r.base.energy_integrable P G b t)
      ((r.base.V_integrable P G b t).const_mul (128 * γ / (δ * τ * μ))),
    integral_const_mul, integral_div, integral_const_mul]

lemma mean_momentum_recurrence (hα0 : 0 ≤ μ * γ) (hα1 : μ * γ ≤ 1) (t : ℕ) :
    (∫ ω, G.U (fun i => r.base.m (t + 1) i ω) ∂P) ≤
      (1 - μ * γ) * (∫ ω, G.U (fun i => r.base.m t i ω) ∂P) +
      4 * (μ * γ) * M * (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) +
      2 * (μ * γ) * ‖b‖ ^ 2 + (μ * γ) ^ 2 * (variance / (n : ℝ)) := by
  let u : Ω → E := fun ω =>
    (1 - μ * γ) • workerMean (fun i => r.base.m t i ω) +
      (μ * γ) • (G.smoothGradient (r.base.x (t + 1) ω) + b) -
      G.smoothGradient G.xstar
  let ζ : Ω → E := fun ω => workerMean (fun i => r.base.noise t i ω)
  have hm := r.base.m_mean_lp P G b t
  have hg := r.base.gradient_mean_lp P G b t
  have hζ := workerMean_memLp (mΩ := mΩ) P (r.base.noise t) (r.base.noise_lp t)
  have hu : MemLp u 2 P :=
    ((hm.const_smul (1 - μ * γ)).add
      ((hg.add (memLp_const b)).const_smul (μ * γ))).sub
        (memLp_const (G.smoothGradient G.xstar))
  have hpm := workerMean_predictable (mΩ := mΩ) P (r.base.beforeSample t)
    (r.base.m t) (r.base.m_predictable t)
  have hpg : AEStronglyMeasurable[r.base.beforeSample t]
      (fun ω => G.smoothGradient (r.base.x (t + 1) ω)) P :=
    workerMean_predictable (mΩ := mΩ) P (r.base.beforeSample t)
      (fun i ω => G.grad i (r.base.x (t + 1) ω)) (r.base.gradient_predictable t)
  have hpu : AEStronglyMeasurable[r.base.beforeSample t] u P :=
    ((hpm.const_smul (1 - μ * γ)).fun_add
      ((hpg.fun_add aestronglyMeasurable_const).const_smul (μ * γ))).fun_sub
        aestronglyMeasurable_const
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hζi := (memLp_two_iff_integrable_sq_norm hζ.aestronglyMeasurable).mp hζ
  have hi := integrable_inner_of_memLp_two (mΩ := mΩ) P u ζ hu hζ
  have hzero := mean_noise_orthogonal (mΩ := mΩ) P (r.base.beforeSample t)
    (r.base.beforeSample_le t) (r.base.noise t) (r.base.noise_lp t)
    (r.base.centered_noise t) u hu hpu
  have hnoise := integral_square_add_smul_centered P u ζ (μ * γ) (variance / (n : ℝ))
    hui hζi hi hzero (r.mean_variance t)
  have heq : (fun ω => G.U (fun i => r.base.m (t + 1) i ω)) =ᵐ[P]
      (fun ω => ‖u ω + (μ * γ) • ζ ω‖ ^ 2) := by
    filter_upwards [r.base.aggregate_momentum_update P G b t] with ω hω
    unfold InnerGeometry.U
    rw [hω]
    congr 1
    dsimp [u, ζ]
    simp only [smul_add, smul_sub, sub_smul, one_smul]
    abel
  have hgi : Integrable (fun ω => ‖G.smoothGradient (r.base.x (t + 1) ω) -
      G.smoothGradient G.xstar‖ ^ 2) P := by
    simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq_norm
      (hg.sub (memLp_const (G.smoothGradient G.xstar))).aestronglyMeasurable).mp
        (hg.sub (memLp_const (G.smoothGradient G.xstar)))
  have hr := (((r.U_integrable P G b t).const_mul (1 - μ * γ)).add
    (hgi.const_mul (2 * (μ * γ)))).add (integrable_const (2 * (μ * γ) * ‖b‖ ^ 2))
  have hdet := integral_mono hui hr (fun ω =>
    momentum_square_bound (μ * γ) hα0 hα1
      (workerMean (fun i => r.base.m t i ω))
      (G.smoothGradient (r.base.x (t + 1) ω)) (G.smoothGradient G.xstar) b)
  rw [integral_add' (((r.U_integrable P G b t).const_mul (1 - μ * γ)).add
      (hgi.const_mul (2 * (μ * γ)))) (integrable_const (2 * (μ * γ) * ‖b‖ ^ 2)),
    integral_add' ((r.U_integrable P G b t).const_mul (1 - μ * γ))
      (hgi.const_mul (2 * (μ * γ))), integral_const_mul, integral_const_mul] at hdet
  simp only [integral_const, probReal_univ, smul_eq_mul] at hdet
  have hgrad : (∫ ω, ‖G.smoothGradient (r.base.x (t + 1) ω) -
      G.smoothGradient G.xstar‖ ^ 2 ∂P) ≤
      2 * M * (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) := by
    have h := integral_mono_ae hgi ((r.base.gap_integrable (t + 1)).const_mul (2 * M))
      (by
        filter_upwards [r.base.feasible (t + 1)] with ω hx
        exact G.global_gradient_interpolation _ hx)
    simpa only [integral_const_mul] using h
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (by positivity : (0 : ℝ) ≤ 2 * (μ * γ))
  rw [integral_congr_ae heq]
  nlinarith only [hnoise, hdet, hgrad']

lemma functional_progress (hτ : 0 < τ) (hγ : 0 < γ)
    (hγτ : γ ≤ τ / 2) (hμτ : μ * τ ≤ 1 / 4096) (t : ℕ) :
    (∫ ω, G.energy τ (r.base.x (t + 1) ω) (fun i => r.base.m (t + 1) i ω) ∂P) ≤
      (∫ ω, G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) ∂P) -
      (μ * γ) * (1 / 8 - 15 * M * τ / 2) *
        (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) -
      5 / (8 * γ) * (∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P) -
      (μ * γ) / 8 * (∫ ω,
        ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
          r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P) -
      1 / (μ * τ) * (∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
        ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
          r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P) +
      15 * (μ * γ) * τ / 4 * (∫ ω, G.U (fun i => r.base.m t i ω) ∂P) +
      5 * γ / (μ * τ) * (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) +
      5 * γ * ‖b‖ ^ 2 + μ * γ ^ 2 / (2 * (n : ℝ)) * variance := by
  have hout :
      (∫ ω, G.energy τ (r.base.x (t + 1) ω) (fun i => r.base.m (t + 1) i ω) ∂P) ≤
        (∫ ω, G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) ∂P) -
        (μ * γ) * (1 / 8 - 15 * M * τ / 2) *
          (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) -
        5 / (8 * γ) * (∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P) -
        (μ * γ) / 8 * (∫ ω,
          ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
            r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P) -
        1 / (μ * τ) * (∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
          ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
            r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P) +
        15 * (μ * γ) * τ / 2 * (∫ ω, G.U (fun i => r.base.m t i ω) / 2 ∂P) +
        5 * γ / (μ * τ) * (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) +
        5 * γ * ‖b‖ ^ 2 + μ * γ ^ 2 / 2 * (variance / (n : ℝ)) := by
    let ζ : Ω → E := fun ω => workerMean (fun i => r.base.noise t i ω)
    have hζ := workerMean_memLp (mΩ := mΩ) P (r.base.noise t) (r.base.noise_lp t)
    have hζsq := (memLp_two_iff_integrable_sq_norm hζ.aestronglyMeasurable).mp hζ
    have hu1 : MemLp (fun ω => r.base.x t ω -
        G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω)) 2 P :=
      (r.base.x_lp t).sub (r.base.auxiliary_lp t)
    have hu2 : MemLp (fun ω => r.base.x (t + 1) ω - G.xstar) 2 P :=
      (r.base.x_lp (t + 1)).sub (memLp_const G.xstar)
    have hu3 : MemLp (fun ω => G.smoothGradient (r.base.x (t + 1) ω) -
        workerMean (fun i => r.base.m t i ω) + b) 2 P :=
      ((r.base.gradient_mean_lp P G b t).sub (r.base.m_mean_lp P G b t)).add (memLp_const b)
    have hp1 : AEStronglyMeasurable[r.base.beforeSample t] (fun ω => r.base.x t ω -
        G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω)) P :=
      (r.base.x_predictable t).fun_sub (r.base.auxiliary_predictable t)
    have hp2 : AEStronglyMeasurable[r.base.beforeSample t]
        (fun ω => r.base.x (t + 1) ω - G.xstar) P :=
      (r.base.next_x_predictable t).fun_sub
        (aestronglyMeasurable_const : AEStronglyMeasurable[r.base.beforeSample t]
          (fun _ : Ω => G.xstar) P)
    have hp3 : AEStronglyMeasurable[r.base.beforeSample t]
        (fun ω => G.smoothGradient (r.base.x (t + 1) ω) -
          workerMean (fun i => r.base.m t i ω) + b) P :=
      ((workerMean_predictable (mΩ := mΩ) P (r.base.beforeSample t)
        (fun i ω => G.grad i (r.base.x (t + 1) ω)) (r.base.gradient_predictable t)).fun_sub
        (workerMean_predictable (mΩ := mΩ) P (r.base.beforeSample t)
          (r.base.m t) (r.base.m_predictable t))).fun_add
        (aestronglyMeasurable_const : AEStronglyMeasurable[r.base.beforeSample t]
          (fun _ : Ω => b) P)
    have hz1 := mean_noise_orthogonal (mΩ := mΩ) P (r.base.beforeSample t) (r.base.beforeSample_le t)
      (r.base.noise t) (r.base.noise_lp t) (r.base.centered_noise t) _ hu1 hp1
    have hz2 := mean_noise_orthogonal (mΩ := mΩ) P (r.base.beforeSample t) (r.base.beforeSample_le t)
      (r.base.noise t) (r.base.noise_lp t) (r.base.centered_noise t) _ hu2 hp2
    have hz3 := mean_noise_orthogonal (mΩ := mΩ) P (r.base.beforeSample t) (r.base.beforeSample_le t)
      (r.base.noise t) (r.base.noise_lp t) (r.base.centered_noise t) _ hu3 hp3
    have hvariance := r.mean_variance t
    apply integrated_functional_progress (mΩ := mΩ) P G.smoothValue G.ψ G.hμ G.M_pos hτ hγ
      hγτ hμτ rfl G.xstar (G.smoothGradient G.xstar) b
      (r.base.x t) (r.base.x (t + 1))
      (fun ω => workerMean (fun i => r.base.m t i ω))
      (fun ω => workerMean (fun i => r.base.v t i ω))
      (fun ω => G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω))
      (fun ω => G.smoothGradient (r.base.x (t + 1) ω))
      (fun ω => workerMean (fun i => r.base.m (t + 1) i ω))
      (fun ω => G.auxiliary τ (r.base.x (t + 1) ω) (fun i => r.base.m (t + 1) i ω)) ζ
      (fun ω => G.U (fun i => r.base.m t i ω) / 2)
      (fun ω => G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω))
    · exact Filter.Eventually.of_forall (fun ω => div_nonneg (G.U_nonnegative _) (by norm_num))
    · exact Filter.Eventually.of_forall (fun ω => G.V_nonnegative _ _)
    · exact (r.U_integrable P G b t).div_const 2
    · exact r.base.V_integrable P G b t
    · exact r.base.energy_integrable P G b t
    · exact r.base.energy_integrable P G b (t + 1)
    · exact r.base.gap_integrable (t + 1)
    · exact r.base.displacement_integrable P G b t
    · exact r.base.first_remainder_integrable P G b t
    · exact r.base.second_remainder_integrable P G b t
    · exact integrable_inner_of_memLp_two (mΩ := mΩ) P _ ζ hu1 hζ
    · exact integrable_inner_of_memLp_two (mΩ := mΩ) P _ ζ hu2 hζ
    · exact integrable_inner_of_memLp_two (mΩ := mΩ) P _ ζ hu3 hζ
    · exact hζsq
    · exact hz1
    · exact hz2
    · exact hz3
    · exact hvariance
    · exact r.base.aggregate_momentum_update P G b t
    · exact Filter.Eventually.of_forall (fun ω => by
        have hs := G.average_strong (r.base.x (t + 1) ω) (r.base.x t ω)
        change G.smoothValue (r.base.x (t + 1) ω) +
          ⟪G.smoothGradient (r.base.x (t + 1) ω), r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ +
          μ / 2 * ‖r.base.x t ω - r.base.x (t + 1) ω‖ ^ 2 ≤ G.smoothValue (r.base.x t ω) at hs
        rw [norm_sub_rev (r.base.x t ω) (r.base.x (t + 1) ω)] at hs
        linarith)
    · exact Filter.Eventually.of_forall (fun ω => G.prox_support_step hτ
        (r.base.x t ω) (workerMean (fun i => r.base.m t i ω))
        (G.auxiliary τ (r.base.x (t + 1) ω) (fun i => r.base.m (t + 1) i ω))
        (G.prox_mem τ hτ
          (r.base.x (t + 1) ω - τ • workerMean (fun i => r.base.m (t + 1) i ω))))
    · filter_upwards [r.base.proximal_update t, r.base.feasible t] with ω hu hx
      have hs := G.prox_support_step hγ (r.base.x t ω) (workerMean (fun i => r.base.v t i ω)) _ hx
      rw [← hu] at hs
      linarith
    · exact Filter.Eventually.of_forall (fun ω => G.average_strong (r.base.x (t + 1) ω) G.xstar)
    · filter_upwards [r.base.proximal_update t, r.base.feasible (t + 1)] with ω hu hy
      have hxy := G.prox_support_step hγ (r.base.x t ω)
        (workerMean (fun i => r.base.v t i ω))
        (G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω))
        (G.prox_mem τ hτ (r.base.x t ω - τ • workerMean (fun i => r.base.m t i ω)))
      rw [← hu] at hxy
      have hyx := G.prox_support_step hτ (r.base.x t ω)
        (workerMean (fun i => r.base.m t i ω)) (r.base.x (t + 1) ω) hy
      exact subgradient_monotonicity G.ψ _ _ _ _ hxy hyx
    · filter_upwards [r.base.feasible (t + 1)] with ω hω
      exact G.global_gradient_interpolation _ hω
    · exact Filter.Eventually.of_forall (fun ω => by
        change G.U (fun i => r.base.m t i ω) ≤ 2 * (G.U (fun i => r.base.m t i ω) / 2)
        linarith)
    · exact Filter.Eventually.of_forall (fun ω => G.average_compression_control _ _)
  rw [integral_div] at hout
  convert hout using 1 <;> ring

lemma upper_comparison (hτ : 0 < τ) (hγ : 0 < γ)
    (hμγ : μ * γ ≤ 1) (hμτ : μ * τ ≤ 1)
    (hsmall : μ * γ + 2 * μ * M * γ ^ 2 ≤ 3) (t : ℕ) :
    (∫ ω, G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) ∂P) ≤
      3 * (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) +
      5 / (μ * γ ^ 2) * (∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P) +
      (∫ ω, ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P) / 8 +
      2 / (μ * τ) * (∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
        ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
          r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P) +
      (∫ ω, G.U (fun i => r.base.m t i ω) ∂P) / (2 * M) +
      4 / μ * (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) := by
  have hout :
      (∫ ω, G.energy τ (r.base.x t ω) (fun i => r.base.m t i ω) ∂P) ≤
        3 * (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) +
        5 / (μ * γ ^ 2) * (∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P) +
        (∫ ω, ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
          r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P) / 8 +
        2 / (μ * τ) * (∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
          ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
            r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P) +
        (∫ ω, G.U (fun i => r.base.m t i ω) / 2 ∂P) / M +
        4 / μ * (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) := by
    apply integrated_upper_comparison (mΩ := mΩ) P G.smoothValue G.ψ G.hμ G.M_pos hτ hγ
      G.hμM hμγ hμτ hsmall G.xstar (G.smoothGradient G.xstar)
      (r.base.x t) (r.base.x (t + 1))
      (fun ω => workerMean (fun i => r.base.m t i ω))
      (fun ω => workerMean (fun i => r.base.v t i ω))
      (fun ω => G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω))
      (fun ω => G.smoothGradient (r.base.x (t + 1) ω))
      (fun ω => G.U (fun i => r.base.m t i ω) / 2)
      (fun ω => G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω))
    · exact r.base.energy_integrable P G b t
    · exact r.base.gap_integrable (t + 1)
    · exact r.base.displacement_integrable P G b t
    · exact r.base.first_remainder_integrable P G b t
    · exact r.base.second_remainder_integrable P G b t
    · exact (r.U_integrable P G b t).div_const 2
    · exact r.base.V_integrable P G b t
    · filter_upwards [r.base.proximal_update t] with ω hu
      have hs := G.prox_support_step hγ (r.base.x t ω)
        (workerMean (fun i => r.base.v t i ω))
        (G.auxiliary τ (r.base.x t ω) (fun i => r.base.m t i ω))
        (G.prox_mem τ hτ (r.base.x t ω - τ • workerMean (fun i => r.base.m t i ω)))
      simpa only [← hu] using hs
    · filter_upwards [r.base.proximal_update t, r.base.feasible t] with ω hu hx
      have hs := G.prox_support_step hγ (r.base.x t ω)
        (workerMean (fun i => r.base.v t i ω)) _ hx
      rw [← hu] at hs
      linarith
    · filter_upwards [r.base.feasible (t + 1)] with ω hx
      exact G.strong_gap _ hx
    · exact Filter.Eventually.of_forall (fun ω => G.smooth_upper (r.base.x (t + 1) ω) (r.base.x t ω))
    · filter_upwards [r.base.feasible (t + 1)] with ω hx
      exact G.global_gradient_interpolation _ hx
    · exact Filter.Eventually.of_forall (fun ω => by
        change G.U (fun i => r.base.m t i ω) ≤ 2 * (G.U (fun i => r.base.m t i ω) / 2)
        linarith)
    · exact Filter.Eventually.of_forall (fun ω => G.average_compression_control _ _)
  rw [integral_div] at hout
  convert hout using 1 <;> ring

lemma objective_control (hτ : 0 < τ) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hμτ : μ * τ ≤ 1) (t : ℕ) :
    (∫ ω, G.gap (r.base.x t ω) ∂P) ≤
      (8 / 7 : ℝ) * (∫ ω, G.independentPotential τ γ δ (r.base.x t ω)
        (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) := by
  have hp : ∀ᵐ ω ∂P, G.gap (r.base.x t ω) ≤
      (8 / 7 : ℝ) * G.independentPotential τ γ δ (r.base.x t ω)
        (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) := by
    filter_upwards [r.base.feasible t] with ω hx
    exact G.gap_le_independentPotential hτ hγ hδ hμτ _ hx _ _
  have h := integral_mono_ae (r.base.gap_integrable t)
    ((r.potential_integrable P G b t).const_mul (8 / 7)) hp
  simpa only [integral_const_mul] using h

lemma contraction (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : τ = 1 / (4096 * M)) (hγ : 0 < γ)
    (hγbound : γ ≤ δ * τ / 128) (hvar : 0 ≤ variance) (t : ℕ) :
    (∫ ω, G.independentPotential τ γ δ (r.base.x (t + 1) ω)
      (fun i => r.base.m (t + 1) i ω) (fun i => r.base.v (t + 1) i ω) ∂P) ≤
      (1 - μ * γ / 512) *
        (∫ ω, G.independentPotential τ γ δ (r.base.x t ω) (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) +
      6 * γ * ‖b‖ ^ 2 + noiseCoefficient (n : ℝ) μ M τ γ δ * variance := by
  obtain ⟨hM, hτpos, hMτ, hMγδ, hγτ, hαpos, hαδ, hα1⟩ :=
    ProximalEf21ScalarCore.tuning_bounds G.hμ G.hμM hδ hδ1 hτ hγ hγbound (α := μ * γ) rfl
  have hhalf : γ ≤ τ / 2 := by
    have hg : γ ≤ τ / 128 :=
      hγbound.trans (div_le_div_of_nonneg_right
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hδ1 hτpos.le) (by norm_num))
    linarith
  have hμτ : μ * τ ≤ 1 / 4096 := by
    have h := mul_le_mul_of_nonneg_right G.hμM hτpos.le
    linarith
  have hμτ1 : μ * τ ≤ 1 := by linarith
  have hMg : M * γ ≤ 1 := by
    have h := (div_le_iff₀ hδ).mp hMγδ
    nlinarith
  have hμg : μ * γ ≤ 1 := hα1
  have hsmall : μ * γ + 2 * μ * M * γ ^ 2 ≤ 3 := by
    have hprod : (μ * γ) * (M * γ) ≤ 1 :=
      (by simpa only [one_mul] using
        mul_le_mul hμg hMg (mul_nonneg hM.le hγ.le) (by norm_num : (0 : ℝ) ≤ 1))
    nlinarith only [hprod, hμg]
  have hE := r.functional_progress P G b hτpos hγ hhalf hμτ t
  have hU := r.mean_momentum_recurrence P G b hαpos.le hα1 t
  have hW := r.base.momentum_recurrence P G b hαpos.le hα1 hvar t
  have hV := r.base.compression_recurrence P G b hδ hδ1 hvar t
  have hg : 0 ≤ ∫ ω, G.gap (r.base.x (t + 1) ω) ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [r.base.feasible (t + 1)] with ω hx
    exact G.gap_nonnegative _ hx
  have hdn : 0 ≤ ∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hun : 0 ≤ ∫ ω, G.U (fun i => r.base.m t i ω) ∂P :=
    integral_nonneg (fun _ => G.U_nonnegative _)
  have hwn : 0 ≤ ∫ ω, G.W (fun i => r.base.m t i ω) ∂P :=
    integral_nonneg (fun _ => G.W_nonnegative _)
  have hvn : 0 ≤ ∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P :=
    integral_nonneg (fun _ => G.V_nonnegative _ _)
  have hrem1 : 0 ≤ ∫ ω,
      ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [r.base.proximal_update t] with ω hu
    have hs := G.prox_support_step hγ (r.base.x t ω)
      (workerMean (fun i => r.base.v t i ω)) G.xstar G.optimum_mem
    rw [← hu, show G.xstar - r.base.x (t + 1) ω = -(r.base.x (t + 1) ω - G.xstar) by abel,
      inner_neg_right] at hs
    change (0 : ℝ) ≤
      ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar
    linarith only [hs]
  have hrem2 : 0 ≤ ∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
      ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [r.base.proximal_update t, r.base.feasible t] with ω hu hx
    have hs := G.prox_support_step hγ (r.base.x t ω)
      (workerMean (fun i => r.base.v t i ω)) (r.base.x t ω) hx
    rw [← hu] at hs
    change (0 : ℝ) ≤ G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
      ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ
    linarith only [hs]
  have hn : (0 : ℝ) < n := by exact_mod_cast G.hn
  have hdescent := assembled_descent G.hμ G.hμM hδ hn hτ hγ hγbound
    (α := μ * γ) rfl hg hdn hun hwn hvn (sq_nonneg ‖b‖) hE hU hW hV
  have hu := r.upper_comparison P G b hτpos hγ hμg hμτ1 hsmall t
  have hupper :
      (∫ ω, G.independentPotential τ γ δ (r.base.x t ω) (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) ≤
      3 * (∫ ω, G.gap (r.base.x (t + 1) ω) ∂P) +
      5 / (μ * γ ^ 2) * (∫ ω, ‖r.base.x (t + 1) ω - r.base.x t ω‖ ^ 2 ∂P) +
      (∫ ω, ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
        r.base.x (t + 1) ω - G.xstar⟫_ℝ - G.ψ (r.base.x (t + 1) ω) + G.ψ G.xstar ∂P) / 8 +
      2 / (μ * τ) * (∫ ω, G.ψ (r.base.x t ω) - G.ψ (r.base.x (t + 1) ω) -
        ⟪γ⁻¹ • (r.base.x t ω - r.base.x (t + 1) ω) - workerMean (fun i => r.base.v t i ω),
          r.base.x t ω - r.base.x (t + 1) ω⟫_ℝ ∂P) +
      65 / (128 * M) * (∫ ω, G.U (fun i => r.base.m t i ω) ∂P) +
      (4 / μ + 128 * γ / (δ * τ * μ)) *
        (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P) +
      (1536 * γ ^ 2 / (δ ^ 2 * τ)) *
        (∫ ω, G.W (fun i => r.base.m t i ω) ∂P) := by
    rw [r.integral_potential P G b t]
    convert add_le_add_right
      (add_le_add_right
        (add_le_add_right hu (128 * γ / (δ * τ * μ) *
          (∫ ω, G.V (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P)))
        ((∫ ω, G.U (fun i => r.base.m t i ω) ∂P) / (128 * M)))
      (1536 * γ ^ 2 / (δ ^ 2 * τ) *
        (∫ ω, G.W (fun i => r.base.m t i ω) ∂P)) using 1 <;> ring
  rw [← r.integral_potential P G b t, ← r.integral_potential P G b (t + 1)] at hdescent
  have hcontract := contraction_from_dissipation
    (noise := 6 * γ * ‖b‖ ^ 2 + noiseCoefficient (n : ℝ) μ M τ γ δ * variance)
    G.hμ hM hγ hτpos hδ rfl hα1 hγbound hμτ1
    hg hdn hrem1 hrem2 hun hwn hvn hupper (by
      simpa only [add_assoc] using hdescent)
  simpa only [add_assoc] using hcontract

lemma inner_contraction_unrolled (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : τ = 1 / (4096 * M)) (hγ : 0 < γ)
    (hγbound : γ ≤ δ * τ / 128) (hvar : 0 ≤ variance) (K : ℕ) :
    (∫ ω, G.independentPotential τ γ δ (r.base.x K ω)
      (fun i => r.base.m K i ω) (fun i => r.base.v K i ω) ∂P) ≤
      Real.exp (-μ * γ * K / 512) *
        (∫ ω, G.independentPotential τ γ δ (r.base.x 0 ω)
          (fun i => r.base.m 0 i ω) (fun i => r.base.v 0 i ω) ∂P) +
      3072 * ‖b‖ ^ 2 / μ + noiseFloor (n : ℝ) μ M τ γ δ * variance := by
  obtain ⟨hM, hτpos, hMτ, _, _, _, _, hα1⟩ :=
    ProximalEf21ScalarCore.tuning_bounds G.hμ G.hμM hδ hδ1 hτ hγ hγbound
      (α := μ * γ) rfl
  have hn : (0 : ℝ) < n := by exact_mod_cast G.hn
  have hμτ : μ * τ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right G.hμM hτpos.le
    linarith
  have hΛ0 : 0 ≤ ∫ ω, G.independentPotential τ γ δ (r.base.x 0 ω)
      (fun i => r.base.m 0 i ω) (fun i => r.base.v 0 i ω) ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [r.base.feasible 0] with ω hx
    exact G.independentPotential_nonnegative hτpos hγ.le hδ hμτ _ hx _ _
  have hμ : 0 < μ := G.hμ
  have hfloor : 0 ≤ 3072 * ‖b‖ ^ 2 / μ + noiseFloor (n : ℝ) μ M τ γ δ * variance := by
    unfold noiseFloor
    positivity
  have hforcing : μ * γ / 512 *
      (3072 * ‖b‖ ^ 2 / μ + noiseFloor (n : ℝ) μ M τ γ δ * variance) =
      6 * γ * ‖b‖ ^ 2 + noiseCoefficient (n : ℝ) μ M τ γ δ * variance := by
    rw [noiseCoefficient_eq (n : ℝ) G.hμ hM hτpos hγ hδ hn]
    field_simp [ne_of_gt G.hμ]
    <;> ring
  have h := affine_contraction_to_exponential
    (fun t => ∫ ω, G.independentPotential τ γ δ (r.base.x t ω)
      (fun i => r.base.m t i ω) (fun i => r.base.v t i ω) ∂P)
    G.hμ hγ (by linarith) hΛ0 hfloor
    (by
      intro t
      rw [hforcing]
      simpa only [add_assoc] using r.contraction P G b hδ hδ1 hτ hγ hγbound hvar t) K
  simpa only [add_assoc] using h

end Trajectory

end LongTails.Proofs.ProximalEf21IndependentInnerTrajectory

end

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

open LongTails.Proofs.ProximalEf21TrajectoryGeometry
open LongTails.Proofs.ProximalEf21Regularization
open LongTails.Proofs.ProximalEf21IndependentInnerTrajectory
open LongTails.Proofs.ProximalEf21IndependentCountedBudget

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : ℕ} {L : ℝ}

abbrev stageGeometry (G : ConvexCompositeGeometry (E := E) n L) (s : ℕ) :
    InnerGeometry (E := E) n (mu L s) (3 * L) :=
  ProximalEf21HomotopyTrajectory.stageGeometry G s

structure HomotopyTrajectory (P : @Measure Ω mΩ) (G : ConvexCompositeGeometry (E := E) n L)
    (x0 : E) (R σ δ H : ℝ) where
  run : ∀ s, Trajectory P (stageGeometry G s) (1 / (12288 * L))
    (gamma L R σ δ s) δ (σ ^ 2 / (batches n L R σ δ s : ℝ))
    ((mu L s) • (G.xstar - x0))
  initial_point : ∀ᵐ ω ∂P, (run 0).base.x 0 ω = x0
  transfer_x : ∀ s, ∀ᵐ ω ∂P,
    (run (s + 1)).base.x 0 ω =
      (run s).base.x (ProximalEf21IndependentCountedBudget.length L R σ δ H s) ω
  transfer_m : ∀ s i, ∀ᵐ ω ∂P,
    (run (s + 1)).base.m 0 i ω =
      (run s).base.m (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω
  transfer_v : ∀ s i, ∀ᵐ ω ∂P,
    (run (s + 1)).base.v 0 i ω =
      (run s).base.v (ProximalEf21IndependentCountedBudget.length L R σ δ H s) i ω

namespace HomotopyTrajectory

variable (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
variable (G : ConvexCompositeGeometry (E := E) n L)
variable (x0 : E) {R σ δ H : ℝ}
variable (r : HomotopyTrajectory P G x0 R σ δ H)

def output (ε : ℝ) (ω : Ω) : E :=
  (r.run (lastStage L R ε)).base.x
    (ProximalEf21IndependentCountedBudget.length L R σ δ H (lastStage L R ε)) ω

end HomotopyTrajectory
end LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

end

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentInitialization

open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21TrajectoryGeometry
open LongTails.Proofs.ProximalEf21Regularization
open LongTails.Proofs.ProximalEf21Initialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {L R : ℝ} (G : ConvexCompositeGeometry (E := E) n L)

lemma initial_potential_bound {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ)
    (hγbound : γ ≤ δ * (1 / (12288 * L)) / 128) (x0 : E) (hx0 : x0 ∈ G.domain)
    (hR : 0 < R) (hdistance : ‖x0 - G.xstar‖ ≤ R) (m v : Fin n → E) :
    (G.regularized (2 * L) (by linarith [G.hL]) (by rfl)).independentPotential (1 / (12288 * L)) γ δ x0 m v ≤
      8192 * (G.gap x0 + L * R ^ 2 +
        ((n : ℝ)⁻¹ * ∑ i, ‖v i - m i‖ ^ 2 +
          (n : ℝ)⁻¹ * ∑ i, ‖m i - G.grad i x0‖ ^ 2) / L) := by
  have hL : 0 < L := G.hL
  let τ : ℝ := 1 / (12288 * L)
  let Q := G.regularized (2 * L) (by linarith [G.hL]) (by rfl)
  let W : ℝ := (n : ℝ)⁻¹ * ∑ i, ‖m i - G.grad i x0‖ ^ 2
  let V : ℝ := (n : ℝ)⁻¹ * ∑ i, ‖v i - m i‖ ^ 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hW0 : 0 ≤ W := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hV0 : 0 ≤ V := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  obtain ⟨hW, hV, hm⟩ := initial_reference_bounds G x0 hx0 hR.le hdistance m v
  change Q.W m ≤ 2 * W + 2 * L ^ 2 * R ^ 2 at hW
  change Q.V m v ≤ V at hV
  change ‖workerMean m - G.smoothGradient G.xstar‖ ^ 2 ≤
    2 * W + 2 * L ^ 2 * R ^ 2 at hm
  obtain ⟨hψ0, hψΔ⟩ := regularizer_reference_bounds G x0 hx0
  have hz : Q.auxiliary τ x0 m ∈ G.domain := G.prox_mem τ hτ _
  have hs := G.optimum_support (Q.auxiliary τ x0 m) hz
  have hmodel := modelDecrease_upper_from_support G.ψ hτ x0 G.xstar
    (workerMean m) (Q.auxiliary τ x0 m) (-G.smoothGradient G.xstar) hs
  simp only [inner_neg_left, ← sub_eq_add_neg] at hmodel
  have hmodel' : modelDecrease G.ψ τ x0 (workerMean m) (Q.auxiliary τ x0 m) ≤
      G.gap x0 + τ * (W + L ^ 2 * R ^ 2) := by
    have hms := mul_le_mul_of_nonneg_left hm (show 0 ≤ τ / 2 by positivity)
    ring_nf at hmodel hms hψΔ ⊢
    linarith only [hmodel, hms, hψΔ]
  have hsq : ‖x0 - G.xstar‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg (x0 - G.xstar)]
  have hcross := neg_inner_young (2 * L) (by positivity)
    (x0 - G.xstar) (workerMean m - G.smoothGradient G.xstar)
  have hcross' : -(G.ψ x0 - G.ψ G.xstar + ⟪workerMean m, x0 - G.xstar⟫_ℝ) / 8 ≤
      3 * L * R ^ 2 / 16 + W / (16 * L) := by
    have hid : G.ψ x0 - G.ψ G.xstar + ⟪workerMean m, x0 - G.xstar⟫_ℝ =
        (G.ψ x0 - G.ψ G.xstar + ⟪G.smoothGradient G.xstar, x0 - G.xstar⟫_ℝ) +
          ⟪x0 - G.xstar, workerMean m - G.smoothGradient G.xstar⟫_ℝ := by
      have hsplit :
          ⟪x0 - G.xstar, workerMean m - G.smoothGradient G.xstar⟫_ℝ =
            ⟪workerMean m, x0 - G.xstar⟫_ℝ -
              ⟪G.smoothGradient G.xstar, x0 - G.xstar⟫_ℝ := by
        rw [inner_sub_right,
          real_inner_comm (workerMean m) (x0 - G.xstar),
          real_inner_comm (G.smoothGradient G.xstar) (x0 - G.xstar)]
      rw [hsplit]
      ring
    rw [hid]
    have hms : ‖workerMean m - G.smoothGradient G.xstar‖ ^ 2 / (32 * L) ≤
        W / (16 * L) + L * R ^ 2 / 16 := by
      apply (div_le_iff₀ (show 0 < 32 * L by positivity)).2
      have hid : (W / (16 * L) + L * R ^ 2 / 16) * (32 * L) =
          2 * W + 2 * L ^ 2 * R ^ 2 := by
        field_simp [ne_of_gt hL]
        <;> ring
      rw [hid]
      exact hm
    have hrs := mul_le_mul_of_nonneg_left hsq (show 0 ≤ L / 8 by positivity)
    have hc : -⟪x0 - G.xstar, workerMean m - G.smoothGradient G.xstar⟫_ℝ / 8 ≤
        L / 8 * ‖x0 - G.xstar‖ ^ 2 +
          ‖workerMean m - G.smoothGradient G.xstar‖ ^ 2 / (32 * L) := by
      convert div_le_div_of_nonneg_right hcross (by norm_num : (0 : ℝ) ≤ 8) using 1 <;> ring
    ring_nf at hc hms hrs hψ0 ⊢
    linarith only [hc, hms, hrs, hψ0]
  have hgap := G.regularized_gap (show 0 < 2 * L by positivity) (le_refl _) x0
  have hgap' : Q.gap x0 ≤ G.gap x0 + L * R ^ 2 := by
    change (G.regularized (2 * L) (by linarith [G.hL]) (by rfl)).gap x0 ≤ _
    rw [hgap]
    have hrs := mul_le_mul_of_nonneg_left hsq G.hL.le
    nlinarith only [hrs]
  have hmodelScaled := div_le_div_of_nonneg_right hmodel' (show 0 ≤ (2 * L) * τ by positivity)
  have hWScaled := div_le_div_of_nonneg_right hW (show 0 ≤ 32 * (3 * L) by positivity)
  have hVScaled := div_le_div_of_nonneg_right hV (show 0 ≤ 2 * L by positivity)
  have hcap : γ ≤ δ * τ / 128 := hγbound
  have hcv : 128 * γ / (δ * τ * (2 * L)) ≤ 1 / (2 * L) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < δ * τ * (2 * L))).2
    have hid : 1 / (2 * L) * (δ * τ * (2 * L)) = δ * τ := by
      field_simp [ne_of_gt hL]
      <;> ring
    rw [hid]
    linarith only [hcap]
  have hsqcap : γ ^ 2 ≤ δ ^ 2 * τ ^ 2 / 16384 := by
    have h := mul_le_mul hcap hcap hγ.le (by positivity : (0 : ℝ) ≤ δ * τ / 128)
    nlinarith only [h]
  have hcw₀ : 1536 * γ ^ 2 / (δ ^ 2 * τ) ≤ 3 * τ / 32 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * τ)).2
    nlinarith only [hsqcap]
  have hcw₁ : 3 * τ / 32 ≤ 1 / (64 * (3 * L)) := by
    apply (mul_le_mul_iff_of_pos_right hL).mp
    dsimp [τ]
    field_simp [ne_of_gt hL]
    <;> norm_num
  have hcw := hcw₀.trans hcw₁
  have hpot : Q.independentPotential τ γ δ x0 m v ≤
      Q.energy τ x0 m + Q.V m v / (2 * L) + Q.W m / (32 * (3 * L)) := by
    have hv := mul_le_mul_of_nonneg_right hcv (Q.V_nonnegative m v)
    have hw := mul_le_mul_of_nonneg_right hcw (Q.W_nonnegative m)
    have hu := div_le_div_of_nonneg_right (Q.U_le_twice_W m)
      (by positivity : (0 : ℝ) ≤ 128 * (3 * L))
    change Q.energy τ x0 m + 128 * γ / (δ * τ * (2 * L)) * Q.V m v +
      Q.U m / (128 * (3 * L)) + 1536 * γ ^ 2 / (δ ^ 2 * τ) * Q.W m ≤ _
    ring_nf at hv hw hu ⊢
    linarith only [hv, hw, hu]
  have hexp : Q.independentPotential τ γ δ x0 m v ≤
      G.gap x0 + L * R ^ 2 + (3 * L * R ^ 2 / 16 + W / (16 * L)) +
      (G.gap x0 + τ * (W + L ^ 2 * R ^ 2)) / ((2 * L) * τ) +
      V / (2 * L) + (2 * W + 2 * L ^ 2 * R ^ 2) / (32 * (3 * L)) := by
    have he : Q.energy τ x0 m + Q.V m v / (2 * L) + Q.W m / (32 * (3 * L)) ≤
        G.gap x0 + L * R ^ 2 + (3 * L * R ^ 2 / 16 + W / (16 * L)) +
        (G.gap x0 + τ * (W + L ^ 2 * R ^ 2)) / ((2 * L) * τ) +
        V / (2 * L) + (2 * W + 2 * L ^ 2 * R ^ 2) / (32 * (3 * L)) := by
      change Q.gap x0 -
        (G.ψ x0 - G.ψ G.xstar + ⟪workerMean m, x0 - G.xstar⟫_ℝ) / 8 +
        modelDecrease G.ψ τ x0 (workerMean m) (Q.auxiliary τ x0 m) / ((2 * L) * τ) +
        Q.V m v / (2 * L) + Q.W m / (32 * (3 * L)) ≤ _
      linarith only [hgap', hcross', hmodelScaled, hWScaled, hVScaled]
    exact hpot.trans he
  have hid : G.gap x0 + L * R ^ 2 + (3 * L * R ^ 2 / 16 + W / (16 * L)) +
      (G.gap x0 + τ * (W + L ^ 2 * R ^ 2)) / ((2 * L) * τ) +
      V / (2 * L) + (2 * W + 2 * L ^ 2 * R ^ 2) / (32 * (3 * L)) =
      6145 * G.gap x0 + (41 / 24 : ℝ) * L * R ^ 2 +
        (7 / 12 : ℝ) * W / L + V / (2 * L) := by
    dsimp [τ]
    field_simp [ne_of_gt G.hL]
    <;> ring
  rw [hid] at hexp
  have hΔ0 := G.base_gap_nonnegative x0 hx0
  have hLR : 0 ≤ L * R ^ 2 := by positivity
  have hWL : 0 ≤ W / L := by positivity
  have hVL : 0 ≤ V / L := by positivity
  change Q.independentPotential τ γ δ x0 m v ≤
    8192 * (G.gap x0 + L * R ^ 2 + (V + W) / L)
  rw [add_div]
  have hidV : V / (2 * L) = (V / L) / 2 := by ring
  rw [hidV] at hexp
  ring_nf at hexp hΔ0 hLR hWL hVL ⊢
  linarith only [hexp, hΔ0, hLR, hWL, hVL]

end LongTails.Proofs.ProximalEf21IndependentInitialization

end

noncomputable section

namespace LongTails.Proofs.ProximalEf21Regularization.ConvexCompositeGeometry

open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry
open LongTails.Proofs.ProximalEf21TrajectoryGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {L : ℝ} (G : ConvexCompositeGeometry (E := E) n L)

lemma regularized_independent_potential_transfer {μ τ δ γold γnew : ℝ}
    (hμ : 0 < μ) (h2μ : 2 * μ ≤ 2 * L)
    (hτ : 0 < τ) (hscale : (2 * μ) * τ ≤ 1)
    (hδ : 0 < δ) (hγnew : 0 ≤ γnew) (hγmono : γnew ≤ γold)
    (x : E) (hx : x ∈ G.domain) (m v : Fin n → E) :
    (G.regularized μ hμ (by linarith)).independentPotential τ γnew δ x m v ≤
      (15 / 7 : ℝ) *
        (G.regularized (2 * μ) (by positivity) h2μ).independentPotential τ γold δ x m v := by
  let oldG := G.regularized (2 * μ) (by positivity) h2μ
  let newG := G.regularized μ hμ (by linarith)
  have hγold : 0 ≤ γold := hγnew.trans hγmono
  have hV : newG.V m v = oldG.V m v := rfl
  have hW : newG.W m = oldG.W m := by
    unfold InnerGeometry.W InnerGeometry.weights newG oldG regularized
    simp only [sub_self, smul_zero, add_zero]
  have hU : newG.U m = oldG.U m := by
    unfold InnerGeometry.U InnerGeometry.smoothGradient newG oldG regularized
    simp only [sub_self, smul_zero, add_zero]
  have hz : newG.auxiliary τ x m = oldG.auxiliary τ x m := rfl
  have hgapnew : newG.gap x = G.gap x + μ / 2 * ‖x - G.xstar‖ ^ 2 :=
    G.regularized_gap hμ (show μ ≤ 2 * L by linarith) x
  have hgapold : oldG.gap x = G.gap x + (2 * μ) / 2 * ‖x - G.xstar‖ ^ 2 :=
    G.regularized_gap (show 0 < 2 * μ by positivity) h2μ x
  have henergy : newG.energy τ x m = oldG.energy τ x m -
      μ / 2 * ‖x - G.xstar‖ ^ 2 +
      modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ) := by
    have hmodel_scale (a : ℝ) : a / (μ * τ) = 2 * (a / ((2 * μ) * τ)) := by
      field_simp [ne_of_gt hμ, ne_of_gt hτ]
    change newG.gap x -
        (G.ψ x - G.ψ G.xstar + ⟪workerMean m, x - G.xstar⟫_ℝ) / 8 +
        modelDecrease G.ψ τ x (workerMean m) (newG.auxiliary τ x m) / (μ * τ) =
      oldG.gap x -
        (G.ψ x - G.ψ G.xstar + ⟪workerMean m, x - G.xstar⟫_ℝ) / 8 +
        modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ) -
        μ / 2 * ‖x - G.xstar‖ ^ 2 +
        modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ)
    rw [hz, hgapnew, hgapold, hmodel_scale]
    ring
  have hcv : 128 * γnew / (δ * τ * μ) ≤
      2 * (128 * γold / (δ * τ * (2 * μ))) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγmono (by norm_num : (0 : ℝ) ≤ 128))
      (by positivity : (0 : ℝ) ≤ δ * τ * μ)
    convert h using 1 <;> ring
  have hcw : 1536 * γnew ^ 2 / (δ ^ 2 * τ) ≤
      1536 * γold ^ 2 / (δ ^ 2 * τ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγnew hγmono 2) (by norm_num))
      (by positivity)
  have hstep : newG.independentPotential τ γnew δ x m v ≤
      oldG.independentPotential τ γold δ x m v - μ / 2 * ‖x - G.xstar‖ ^ 2 +
      modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ) +
      128 * γold / (δ * τ * (2 * μ)) * oldG.V m v := by
    have hv := mul_le_mul_of_nonneg_right hcv (oldG.V_nonnegative m v)
    have hw := mul_le_mul_of_nonneg_right hcw (oldG.W_nonnegative m)
    change newG.energy τ x m + 128 * γnew / (δ * τ * μ) * newG.V m v +
      newG.U m / (128 * (3 * L)) + 1536 * γnew ^ 2 / (δ ^ 2 * τ) * newG.W m ≤
      (oldG.energy τ x m + 128 * γold / (δ * τ * (2 * μ)) * oldG.V m v +
        oldG.U m / (128 * (3 * L)) + 1536 * γold ^ 2 / (δ ^ 2 * τ) * oldG.W m) -
        μ / 2 * ‖x - G.xstar‖ ^ 2 +
        modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ) +
        128 * γold / (δ * τ * (2 * μ)) * oldG.V m v
    rw [henergy, hV, hW, hU]
    linarith only [hv, hw]
  have hlo := oldG.independentPotential_lower (γ := γold) (δ := δ) hτ hscale x hx m v
  have hgap := oldG.gap_nonnegative x hx
  have hu := oldG.U_nonnegative m
  have hw := oldG.W_nonnegative m
  have hv := oldG.V_nonnegative m v
  have hL : 0 < L := G.hL
  have hrest : 0 ≤ (7 / 8 : ℝ) * oldG.gap x +
      oldG.U m / (128 * (3 * L)) + 1536 * γold ^ 2 / (δ ^ 2 * τ) * oldG.W m := by
    positivity
  have hcontrol : (7 / 8 : ℝ) *
      (modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) / ((2 * μ) * τ)) +
      128 * γold / (δ * τ * (2 * μ)) * oldG.V m v ≤
      oldG.independentPotential τ γold δ x m v := by
    change (7 / 8 : ℝ) * oldG.gap x +
      (7 / 8 : ℝ) * modelDecrease G.ψ τ x (workerMean m) (oldG.auxiliary τ x m) /
        ((2 * μ) * τ) + 128 * γold / (δ * τ * (2 * μ)) * oldG.V m v +
        oldG.U m / (128 * (3 * L)) + 1536 * γold ^ 2 / (δ ^ 2 * τ) * oldG.W m ≤
      oldG.independentPotential τ γold δ x m v at hlo
    ring_nf at hlo hrest ⊢
    linarith only [hlo, hrest]
  have hdrop : 0 ≤ μ / 2 * ‖x - G.xstar‖ ^ 2 := by positivity
  have hvterm : 0 ≤ 128 * γold / (δ * τ * (2 * μ)) * oldG.V m v := by positivity
  change newG.independentPotential τ γnew δ x m v ≤
    (15 / 7 : ℝ) * oldG.independentPotential τ γold δ x m v
  ring_nf at hstep hcontrol hdrop hvterm ⊢
  linarith only [hstep, hcontrol, hdrop, hvterm]

end LongTails.Proofs.ProximalEf21Regularization.ConvexCompositeGeometry

end

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentScalarCore

lemma noiseFloor_bound {N μ M τ γ δ variance R : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hM : 0 < M) (hτ : 0 < τ)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hμM : μ ≤ M) (hvar : 0 ≤ variance)
    (hmean : γ * variance / N ≤ μ * R ^ 2)
    (hlocal : γ ^ 2 * variance / (δ * τ) ≤ μ * R ^ 2 / 128)
    (hsmall : μ * γ / δ ≤ 1 / 524288) :
    noiseFloor N μ M τ γ δ * variance ≤ 1024 * μ * R ^ 2 := by
  have hratio : μ / M ≤ 1 := (div_le_one hM).2 hμM
  have h₁ := mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 256)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul hratio hmean (by positivity) (by norm_num : (0 : ℝ) ≤ 1))
    (by norm_num : (0 : ℝ) ≤ 4)
  have h₃ := mul_le_mul_of_nonneg_left hlocal (by norm_num : (0 : ℝ) ≤ 65536)
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul hsmall hlocal (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 524288))
    (by norm_num : (0 : ℝ) ≤ 786432)
  have hid : noiseFloor N μ M τ γ δ * variance =
      256 * (γ * variance / N) + 4 * (μ / M * (γ * variance / N)) +
      65536 * (γ ^ 2 * variance / (δ * τ)) +
      786432 * (μ * γ / δ * (γ ^ 2 * variance / (δ * τ))) := by
    unfold noiseFloor
    ring
  rw [hid]
  have hd : 0 ≤ μ * R ^ 2 := by positivity
  ring_nf at h₁ h₂ h₃ h₄ hd ⊢
  linarith only [h₁, h₂, h₃, h₄, hd]

end LongTails.Proofs.ProximalEf21IndependentScalarCore

namespace LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

open LongTails.Proofs.ProximalEf21Regularization
open LongTails.Proofs.ProximalEf21IndependentScalarCore
open LongTails.Proofs.ProximalEf21IndependentCountedBudget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {L R σ δ : ℝ}

lemma scheduled_noise_floor (hnNat : 0 < n) (hL : 0 < L)
    (hR : 0 < R) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : ℕ) :
    noiseFloor (n : ℝ) (mu L s) (3 * L) (1 / (12288 * L))
      (gamma L R σ δ s) δ * (σ ^ 2 / (batches n L R σ δ s : ℝ)) ≤
      1024 * mu L s * R ^ 2 := by
  let τ : ℝ := 1 / (12288 * L)
  let γ : ℝ := gamma L R σ δ s
  let μ : ℝ := mu L s
  let B : ℝ := batches n L R σ δ s
  have hM : 0 < 3 * L := by positivity
  have hμ : 0 < μ := mu_positive hL s
  have hμM : μ ≤ 3 * L := by
    have h := mu_le_initial hL s
    dsimp [μ]
    linarith only [h, hL]
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ = 1 / (4096 * (3 * L)) := by dsimp [τ]; ring
  have hγ : 0 < γ := gamma_positive (σ := σ) hL hR hδ s
  have hγcap : γ ≤ δ * τ / 128 := gamma_le_model s
  have hn : (0 : ℝ) < n := by exact_mod_cast hnNat
  have hB : 0 < B := by dsimp [B]; exact_mod_cast batches_positive n L R σ δ s
  have hB1 : (1 : ℝ) ≤ B := by
    have h : 1 ≤ batches n L R σ δ s := batches_positive n L R σ δ s
    dsimp [B]
    exact_mod_cast h
  have hvar : 0 ≤ σ ^ 2 / B := by positivity
  have hmean : γ * (σ ^ 2 / B) / (n : ℝ) ≤ μ * R ^ 2 := by
    have h := batch_floor (σ := σ) hnNat hL hR hδ s
    change γ * σ ^ 2 / ((n : ℝ) * B) ≤ μ * R ^ 2 at h
    convert h using 1 <;> ring
  have hcap := gamma_noise_cap hL hR hσ hδ s
  have hlocal₀ : γ ^ 2 * σ ^ 2 / (δ * τ) ≤ μ * R ^ 2 / 128 := by
    apply (div_le_iff₀ (mul_pos hδ hτ)).2
    change γ ^ 2 * σ ^ 2 ≤ δ * μ * R ^ 2 / (1572864 * L) at hcap
    convert hcap using 1 <;> dsimp [τ] <;> ring
  have hlocal : γ ^ 2 * (σ ^ 2 / B) / (δ * τ) ≤ μ * R ^ 2 / 128 := by
    have hdrop := div_le_self (by positivity : (0 : ℝ) ≤ γ ^ 2 * σ ^ 2 / (δ * τ)) hB1
    have h := hdrop.trans hlocal₀
    convert h using 1 <;> ring
  obtain ⟨_, _, _, _, _, _, hαδ, _⟩ :=
    ProximalEf21ScalarCore.tuning_bounds hμ hμM hδ hδ1 hτeq hγ hγcap
      (α := μ * γ) rfl
  have hsmall : μ * γ / δ ≤ 1 / 524288 := by
    apply (div_le_iff₀ hδ).2
    linarith only [hαδ]
  exact noiseFloor_bound hn hμ hM hτ hγ.le hδ hμM hvar hmean hlocal hsmall

end LongTails.Proofs.ProximalEf21IndependentHomotopyTrajectory

end
