import LongTails.Proofs.ProximalEf21Step
import LongTails.Proofs.ProximalEf21Tuning

/-!
# Independent-worker EF21: four-component energy and scalar descent

The deterministic proximal geometry is shared with the original theorem.  The
new energy retains the squared error of the *mean* momentum separately from the
weighted mean of the local squared errors.  Worker independence enters only in
the stochastic bound for this new component, in `ProximalEf21IndependentBound`.
-/

open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.ProximalEf21TrajectoryGeometry.InnerGeometry

open LongTails.Proofs.ProximalEf21Averages
open LongTails.Proofs.ProximalEf21Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {μ M : ℝ} (G : InnerGeometry (E := E) n μ M)

/-- Squared error of the worker mean, as distinct from `G.W`. -/
def U (m : Fin n → E) : ℝ :=
  ‖workerMean m - G.smoothGradient G.xstar‖ ^ 2

lemma U_nonnegative (m : Fin n → E) : 0 ≤ G.U m := sq_nonneg _

lemma U_le_twice_W (m : Fin n → E) : G.U m ≤ 2 * G.W m :=
  G.average_momentum_control m

/-- Four-component Lyapunov function for independent worker samples. -/
def independentPotential (τ γ δ : ℝ) (x : E) (m v : Fin n → E) : ℝ :=
  G.energy τ x m + 128 * γ / (δ * τ * μ) * G.V m v +
    G.U m / (128 * M) + 1536 * γ ^ 2 / (δ ^ 2 * τ) * G.W m

lemma independentPotential_lower {τ γ δ : ℝ}
    (hτ : 0 < τ) (hμτ : μ * τ ≤ 1)
    (x : E) (hx : x ∈ G.domain) (m v : Fin n → E) :
    (7 / 8 : ℝ) * G.gap x +
      (7 / 8 : ℝ) * modelDecrease G.ψ τ x (workerMean m) (G.auxiliary τ x m) /
        (μ * τ) + 128 * γ / (δ * τ * μ) * G.V m v +
      G.U m / (128 * M) + 1536 * γ ^ 2 / (δ ^ 2 * τ) * G.W m ≤
        G.independentPotential τ γ δ x m v := by
  have h := G.energy_lower hτ hμτ x hx m
  unfold independentPotential
  ring_nf at h ⊢
  linarith only [h]

lemma independentPotential_nonnegative {τ γ δ : ℝ}
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hμτ : μ * τ ≤ 1)
    (x : E) (hx : x ∈ G.domain) (m v : Fin n → E) :
    0 ≤ G.independentPotential τ γ δ x m v := by
  have he := G.energy_lower hτ hμτ x hx m
  have hg := G.gap_nonnegative x hx
  have hq := G.model_nonnegative hτ x hx m
  have hu := G.U_nonnegative m
  have hv := G.V_nonnegative m v
  have hw := G.W_nonnegative m
  have hμ : 0 < μ := G.hμ
  have hM : 0 < M := G.M_pos
  have hE : 0 ≤ G.energy τ x m :=
    (by positivity : (0 : ℝ) ≤ (7 / 8 : ℝ) *
      (G.gap x + modelDecrease G.ψ τ x (workerMean m) (G.auxiliary τ x m) /
        (μ * τ))).trans he
  unfold independentPotential
  positivity

lemma gap_le_independentPotential {τ γ δ : ℝ}
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hμτ : μ * τ ≤ 1)
    (x : E) (hx : x ∈ G.domain) (m v : Fin n → E) :
    G.gap x ≤ (8 / 7 : ℝ) * G.independentPotential τ γ δ x m v := by
  have h := G.independentPotential_lower (γ := γ) (δ := δ) hτ hμτ x hx m v
  have hq := G.model_nonnegative hτ x hx m
  have hu := G.U_nonnegative m
  have hv := G.V_nonnegative m v
  have hw := G.W_nonnegative m
  have hμ : 0 < μ := G.hμ
  have hM : 0 < M := G.M_pos
  have hrest : 0 ≤
      (7 / 8 : ℝ) * modelDecrease G.ψ τ x (workerMean m) (G.auxiliary τ x m) /
        (μ * τ) + 128 * γ / (δ * τ * μ) * G.V m v +
      G.U m / (128 * M) + 1536 * γ ^ 2 / (δ ^ 2 * τ) * G.W m := by positivity
  linarith only [h, hrest]

end LongTails.Proofs.ProximalEf21TrajectoryGeometry.InnerGeometry

namespace LongTails.Proofs.ProximalEf21IndependentScalarCore

open LongTails.Proofs.ProximalEf21ScalarCore

/-- The exact noise coefficient used with the conservative local compression bound. -/
def noiseCoefficient (N μ M τ γ δ : ℝ) : ℝ :=
  μ * γ ^ 2 / (2 * N) + (μ * γ) ^ 2 *
    (1 / (128 * M * N) + 128 * γ / (δ * τ * μ) +
      1536 * γ ^ 2 / (δ ^ 2 * τ))

/-- Noise floor after division by the contraction parameter `μ * γ / 512`. -/
def noiseFloor (N μ M τ γ δ : ℝ) : ℝ :=
  256 * γ / N + 4 * μ * γ / (M * N) +
    65536 * γ ^ 2 / (δ * τ) + 786432 * μ * γ ^ 3 / (δ ^ 2 * τ)

lemma noiseCoefficient_eq (N : ℝ) {μ M τ γ δ : ℝ}
    (hμ : 0 < μ) (hM : 0 < M) (hτ : 0 < τ) (hγ : 0 < γ)
    (hδ : 0 < δ) (hN : 0 < N) :
    noiseCoefficient N μ M τ γ δ = μ * γ / 512 * noiseFloor N μ M τ γ δ := by
  unfold noiseCoefficient noiseFloor
  field_simp [ne_of_gt hμ, ne_of_gt hM, ne_of_gt hτ,
    ne_of_gt hγ, ne_of_gt hδ, ne_of_gt hN]
  <;> ring

lemma coefficient_conditions {μ M δ τ γ : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hδ : 0 < δ)
    (hτ : τ = 1 / (4096 * M)) (hγ : 0 < γ)
    (hγbound : γ ≤ δ * τ / 128) :
    3 / 32 - 15 * M * τ / 2 - 7680 * M * γ ^ 2 / (δ ^ 2 * τ) ≥ 1 / 32 ∧
    15 * τ / 4 - 1 / (128 * M) ≤ -1 / (256 * M) ∧
    5 + μ / (64 * M) + 3840 * μ * γ ^ 2 / (δ ^ 2 * τ) ≤ 6 := by
  have hM : 0 < M := lt_of_lt_of_le hμ hμM
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hMt : M * τ = 1 / 4096 := by
    rw [hτ]
    field_simp [ne_of_gt hM]
    <;> ring
  have hsq : γ ^ 2 ≤ δ ^ 2 * τ ^ 2 / 16384 := by
    have h := mul_le_mul hγbound hγbound hγ.le
      (by positivity : (0 : ℝ) ≤ δ * τ / 128)
    nlinarith only [h]
  have hQ : γ ^ 2 / (δ ^ 2 * τ) ≤ τ / 16384 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * τ)).2
    nlinarith only [hsq]
  have hMQ : M * (γ ^ 2 / (δ ^ 2 * τ)) ≤ 1 / 67108864 := by
    have h := mul_le_mul_of_nonneg_left hQ hM.le
    nlinarith only [h, hMt]
  have hμQ : μ * (γ ^ 2 / (δ ^ 2 * τ)) ≤ 1 / 67108864 :=
    (mul_le_mul_of_nonneg_right hμM (by positivity)).trans hMQ
  have hμ64 : μ / (64 * M) ≤ 1 / 64 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * M)).2
    linarith only [hμM]
  refine ⟨?_, ?_, ?_⟩
  · have hid :
        3 / 32 - 15 * M * τ / 2 - 7680 * M * γ ^ 2 / (δ ^ 2 * τ) =
          3 / 32 - 15 * (M * τ) / 2 - 7680 * (M * (γ ^ 2 / (δ ^ 2 * τ))) := by ring
    rw [hid, hMt]
    linarith only [hMQ]
  · apply (mul_le_mul_iff_of_pos_left hM).mp
    have hleft : M * (15 * τ / 4 - 1 / (128 * M)) =
        15 * (M * τ) / 4 - 1 / 128 := by
      field_simp [ne_of_gt hM]
      <;> ring
    have hright : M * (-1 / (256 * M)) = -1 / 256 := by
      field_simp [ne_of_gt hM]
      <;> ring
    rw [hleft, hright, hMt]
    norm_num
  · have hid : 3840 * μ * γ ^ 2 / (δ ^ 2 * τ) =
        3840 * (μ * (γ ^ 2 / (δ ^ 2 * τ))) := by ring
    rw [hid]
    linarith only [hμ64, hμQ]

lemma assembled_descent
    {E₀ E₁ U₀ U₁ V₀ V₁ W₀ W₁ Δ displacement remainder₁ remainder₂
      biasSq variance N μ M δ τ γ α : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hδ : 0 < δ) (hN : 0 < N)
    (hτ : τ = 1 / (4096 * M)) (hγ : 0 < γ)
    (hγbound : γ ≤ δ * τ / 128) (hα : α = μ * γ)
    (hΔ : 0 ≤ Δ) (hd : 0 ≤ displacement)
    (hU : 0 ≤ U₀) (hW : 0 ≤ W₀) (hV : 0 ≤ V₀) (hb : 0 ≤ biasSq)
    (hE : E₁ ≤ E₀ - α * (1 / 8 - 15 * M * τ / 2) * Δ -
      5 / (8 * γ) * displacement - α / 8 * remainder₁ -
      1 / (μ * τ) * remainder₂ + 15 * α * τ / 4 * U₀ +
      5 * γ / (μ * τ) * V₀ + 5 * γ * biasSq + μ * γ ^ 2 / (2 * N) * variance)
    (hUstep : U₁ ≤ (1 - α) * U₀ + 4 * α * M * Δ +
      2 * α * biasSq + α ^ 2 * (variance / N))
    (hWstep : W₁ ≤ (1 - α) * W₀ + 4 * α * M * Δ +
      2 * α * biasSq + α ^ 2 * variance)
    (hVstep : V₁ ≤ (1 - δ / 2) * V₀ + 6 * α ^ 2 / δ * W₀ +
      12 * α ^ 2 * M / δ * Δ + 6 * α ^ 2 / δ * biasSq + α ^ 2 * variance) :
    E₁ + 128 * γ / (δ * τ * μ) * V₁ + U₁ / (128 * M) +
      1536 * γ ^ 2 / (δ ^ 2 * τ) * W₁ ≤
      (E₀ + 128 * γ / (δ * τ * μ) * V₀ + U₀ / (128 * M) +
        1536 * γ ^ 2 / (δ ^ 2 * τ) * W₀) - α / 32 * Δ -
      1 / (2 * γ) * displacement - α / 8 * remainder₁ -
      1 / (μ * τ) * remainder₂ - α / (256 * M) * U₀ -
      (128 * γ / (δ * τ * μ)) * δ / 4 * V₀ -
      α / 2 * (1536 * γ ^ 2 / (δ ^ 2 * τ)) * W₀ +
      6 * γ * biasSq + noiseCoefficient N μ M τ γ δ * variance := by
  have hM : 0 < M := lt_of_lt_of_le hμ hμM
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hαpos : 0 < α := by rw [hα]; positivity
  obtain ⟨hcΔ, hcU, hcb⟩ := coefficient_conditions hμ hμM hδ hτ hγ hγbound
  have hsum := add_le_add
    (add_le_add
      (add_le_add hE (mul_le_mul_of_nonneg_left hVstep
        (by positivity : (0 : ℝ) ≤ 128 * γ / (δ * τ * μ))))
      (div_le_div_of_nonneg_right hUstep (by positivity : (0 : ℝ) ≤ 128 * M)))
    (mul_le_mul_of_nonneg_left hWstep
      (by positivity : (0 : ℝ) ≤ 1536 * γ ^ 2 / (δ ^ 2 * τ)))
  have hid :
      (E₀ - α * (1 / 8 - 15 * M * τ / 2) * Δ -
        5 / (8 * γ) * displacement - α / 8 * remainder₁ -
        1 / (μ * τ) * remainder₂ + 15 * α * τ / 4 * U₀ +
        5 * γ / (μ * τ) * V₀ + 5 * γ * biasSq + μ * γ ^ 2 / (2 * N) * variance) +
      128 * γ / (δ * τ * μ) * ((1 - δ / 2) * V₀ + 6 * α ^ 2 / δ * W₀ +
        12 * α ^ 2 * M / δ * Δ + 6 * α ^ 2 / δ * biasSq + α ^ 2 * variance) +
      ((1 - α) * U₀ + 4 * α * M * Δ + 2 * α * biasSq + α ^ 2 * (variance / N)) /
        (128 * M) +
      1536 * γ ^ 2 / (δ ^ 2 * τ) *
        ((1 - α) * W₀ + 4 * α * M * Δ + 2 * α * biasSq + α ^ 2 * variance) =
      (E₀ + 128 * γ / (δ * τ * μ) * V₀ + U₀ / (128 * M) +
        1536 * γ ^ 2 / (δ ^ 2 * τ) * W₀) -
      α * (3 / 32 - 15 * M * τ / 2 - 7680 * M * γ ^ 2 / (δ ^ 2 * τ)) * Δ -
      5 / (8 * γ) * displacement - α / 8 * remainder₁ -
      1 / (μ * τ) * remainder₂ + α * (15 * τ / 4 - 1 / (128 * M)) * U₀ -
      59 * γ / (μ * τ) * V₀ - α / 2 * (1536 * γ ^ 2 / (δ ^ 2 * τ)) * W₀ +
      γ * (5 + μ / (64 * M) + 3840 * μ * γ ^ 2 / (δ ^ 2 * τ)) * biasSq +
      noiseCoefficient N μ M τ γ δ * variance := by
    rw [hα]
    unfold noiseCoefficient
    field_simp [ne_of_gt hμ, ne_of_gt hM, ne_of_gt hδ,
      ne_of_gt hτpos, ne_of_gt hγ, ne_of_gt hN]
    <;> ring
  rw [hid] at hsum
  have hgap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcΔ hΔ) hαpos.le
  have hmean := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcU hU) hαpos.le
  have hbias := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcb hb) hγ.le
  have hvc : (128 * γ / (δ * τ * μ)) * δ / 4 ≤ 59 * γ / (μ * τ) := by
    have hid : (128 * γ / (δ * τ * μ)) * δ / 4 = 32 * γ / (μ * τ) := by
      field_simp [ne_of_gt hδ, ne_of_gt hτpos, ne_of_gt hμ]
      <;> ring
    rw [hid]
    have hp : 0 ≤ γ / (μ * τ) := by positivity
    ring_nf at hp ⊢
    linarith only [hp]
  have hvterm := mul_le_mul_of_nonneg_right hvc hV
  have hdc : (1 : ℝ) / (2 * γ) ≤ 5 / (8 * γ) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * γ)
      (by positivity : (0 : ℝ) < 8 * γ)).2
    linarith only [hγ]
  have hdterm := mul_le_mul_of_nonneg_right hdc hd
  ring_nf at hsum hgap hmean hbias hvterm hdterm ⊢
  linarith only [hsum, hgap, hmean, hbias, hvterm, hdterm]

lemma contraction_from_dissipation
    {Λ Λnext Δ displacement remainder₁ remainder₂ U W V noise μ M γ τ α δ : ℝ}
    (hμ : 0 < μ) (hM : 0 < M) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hα : α = μ * γ) (hα1 : α ≤ 1)
    (hγbound : γ ≤ δ * τ / 128) (hμτ : μ * τ ≤ 1)
    (hΔ : 0 ≤ Δ) (hd : 0 ≤ displacement)
    (hr₁ : 0 ≤ remainder₁) (hr₂ : 0 ≤ remainder₂)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hupper : Λ ≤
      3 * Δ + 5 / (μ * γ ^ 2) * displacement + remainder₁ / 8 +
      2 / (μ * τ) * remainder₂ + 65 / (128 * M) * U +
      (4 / μ + 128 * γ / (δ * τ * μ)) * V +
      (1536 * γ ^ 2 / (δ ^ 2 * τ)) * W)
    (hdescent : Λnext ≤
      Λ - α / 32 * Δ - 1 / (2 * γ) * displacement - α / 8 * remainder₁ -
      1 / (μ * τ) * remainder₂ - α / (256 * M) * U -
      (128 * γ / (δ * τ * μ)) * δ / 4 * V -
      α / 2 * (1536 * γ ^ 2 / (δ ^ 2 * τ)) * W + noise) :
    Λnext ≤ (1 - α / 512) * Λ + noise := by
  have hαpos : 0 < α := by rw [hα]; positivity
  have h₁ : α / 512 * 3 ≤ α / 32 := by linarith only [hαpos]
  have h₂ : α / 512 * (5 / (μ * γ ^ 2)) ≤ 1 / (2 * γ) := by
    rw [hα]
    have heq : μ * γ / 512 * (5 / (μ * γ ^ 2)) = 5 / (512 * γ) := by
      field_simp [ne_of_gt hμ, ne_of_gt hγ]
      <;> ring
    rw [heq]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 512 * γ)
      (by positivity : (0 : ℝ) < 2 * γ)).2
    linarith only [hγ]
  have h₃ : α / 512 * (1 / 8) ≤ α / 8 := by linarith only [hαpos]
  have h₄ : α / 512 * (2 / (μ * τ)) ≤ 1 / (μ * τ) := by
    have heq : α / 512 * (2 / (μ * τ)) = (α / 256) / (μ * τ) := by ring
    rw [heq]
    apply (div_le_div_iff_of_pos_right (mul_pos hμ hτ)).2
    linarith only [hα1]
  have h₅ : α / 512 * (65 / (128 * M)) ≤ α / (256 * M) := by
    apply (mul_le_mul_iff_of_pos_right hM).mp
    have heq₁ : α / 512 * (65 / (128 * M)) * M = 65 * α / 65536 := by
      field_simp [ne_of_gt hM]
      <;> ring
    have heq₂ : α / (256 * M) * M = α / 256 := by
      field_simp [ne_of_gt hM]
      <;> ring
    rw [heq₁, heq₂]
    linarith only [hαpos]
  have hcv : 128 * γ / (δ * τ * μ) ≤ 1 / μ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < δ * τ * μ)).2
    have hid : 1 / μ * (δ * τ * μ) = δ * τ := by
      field_simp [ne_of_gt hμ]
      <;> ring
    rw [hid]
    linarith only [hγbound]
  have h₆ : α / 512 * (4 / μ + 128 * γ / (δ * τ * μ)) ≤
      (128 * γ / (δ * τ * μ)) * δ / 4 := by
    have hleft := mul_le_mul_of_nonneg_left hcv
      (by positivity : (0 : ℝ) ≤ α / 512)
    have hid₁ : α / 512 * (4 / μ + 1 / μ) = 5 * γ / 512 := by
      rw [hα]
      field_simp [ne_of_gt hμ]
      <;> ring
    have hid₂ : (128 * γ / (δ * τ * μ)) * δ / 4 = 32 * γ / (μ * τ) := by
      field_simp [ne_of_gt hδ, ne_of_gt hτ, ne_of_gt hμ]
      <;> ring
    have hright : 5 * γ / 512 ≤ 32 * γ / (μ * τ) := by
      apply (le_div_iff₀ (mul_pos hμ hτ)).2
      have h := mul_le_mul_of_nonneg_left hμτ (by positivity : (0 : ℝ) ≤ 5 * γ / 512)
      nlinarith only [h, hγ]
    rw [hid₂]
    calc
      α / 512 * (4 / μ + 128 * γ / (δ * τ * μ)) ≤ α / 512 * (4 / μ + 1 / μ) := by
        nlinarith only [hleft]
      _ = 5 * γ / 512 := hid₁
      _ ≤ 32 * γ / (μ * τ) := hright
  have h₇ : α / 512 * (1536 * γ ^ 2 / (δ ^ 2 * τ)) ≤
      α / 2 * (1536 * γ ^ 2 / (δ ^ 2 * τ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hαpos]
  have hs := mul_le_mul_of_nonneg_left hupper (by positivity : (0 : ℝ) ≤ α / 512)
  have ht₁ := mul_le_mul_of_nonneg_right h₁ hΔ
  have ht₂ := mul_le_mul_of_nonneg_right h₂ hd
  have ht₃ := mul_le_mul_of_nonneg_right h₃ hr₁
  have ht₄ := mul_le_mul_of_nonneg_right h₄ hr₂
  have ht₅ := mul_le_mul_of_nonneg_right h₅ hU
  have ht₆ := mul_le_mul_of_nonneg_right h₆ hV
  have ht₇ := mul_le_mul_of_nonneg_right h₇ hW
  ring_nf at hs ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ ht₇ hdescent ⊢
  linarith only [hs, ht₁, ht₂, ht₃, ht₄, ht₅, ht₆, ht₇, hdescent]

lemma affine_contraction_to_exponential (Λ : ℕ → ℝ) {μ γ a : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hsmall : μ * γ ≤ 512)
    (hΛ : 0 ≤ Λ 0) (ha : 0 ≤ a)
    (hstep : ∀ t, Λ (t + 1) ≤ (1 - μ * γ / 512) * Λ t + μ * γ / 512 * a)
    (K : ℕ) : Λ K ≤ Real.exp (-μ * γ * K / 512) * Λ 0 + a := by
  have hq : 0 ≤ 1 - μ * γ / 512 := by linarith
  have h := centered_contraction_unroll Λ (1 - μ * γ / 512) a hq
    (by intro t; simpa only [sub_sub_cancel] using hstep t) K
  have he : 1 - μ * γ / 512 ≤ Real.exp (-μ * γ / 512) := by
    linarith only [Real.add_one_le_exp (-μ * γ / 512)]
  have hp := pow_le_pow_left₀ hq he K
  have hpowexp : (Real.exp (-μ * γ / 512)) ^ K = Real.exp (-μ * γ * K / 512) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpowexp] at hp
  have ht := mul_le_mul_of_nonneg_right hp hΛ
  have hd := mul_nonneg (pow_nonneg hq K) ha
  nlinarith only [h, ht, hd]

end LongTails.Proofs.ProximalEf21IndependentScalarCore

end
