import LongTails.Algorithms.ProximalEf21VariantB
import LongTails.Proofs.ProximalEf21VariantBBound
import LongTails.Proofs.ProximalEf21VariantBIntegration
import LongTails.Proofs.ProximalEf21VariantBTelescope
import LongTails.Proofs.ProximalEf21VariantBRun
import LongTails.Proofs.ProximalEf21VariantBTuning

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB (T B D D0 calls)
open LongTails.Algorithms.ProximalEf21VariantB (outputWithCounts)

variable {p : Params} (O : Oracle (Query p) (Reply p) 4)

lemma gap_rate (hp : spec.valid p) {I : Instance p}
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) :
    (∫ ω, finiteObjective I (run O (T p) ω).x - finiteObjective I I.xstar
      ∂executionMeasure p O) ≤
    32 * p.L * p.R ^ 2 / (T p : ℝ) ^ 2 +
      8 * p.σ * p.R / Real.sqrt ((p.workers : ℝ) * B p * T p) :=
  gap_of_recurrence O hp hg ho (energy_integrable O hp hg ho)
    (fun k => energy_step O hp hg ho k (pointwise O hp hg ho k))

lemma execute_success (hp : spec.valid p) {I : Instance p}
    (hg : ProblemAssumptions p I) (ho : OracleAssumptions p I O) :
    LongTails.Setups.StochasticProximalEf21VariantB.spec.successful p I
      (fun ω : Randomness p O => outputWithCounts p O (calls p) ω.1 ω.2)
      ⟨executionMeasure p O, inferInstance⟩ := by
  have he : (fun ω : Randomness p O => outputWithCounts p O (calls p) ω.1 ω.2) =
      (fun ω => ((run O (T p) ω).x, T p * B p, T p * D p + D0 p, T p)) := by
    funext ω
    exact execute_eq O (horizon_pos hp) ω
  rw [he]
  have hr := regular O hp hg ho (T p)
  exact ⟨hr.x_global.prodMk measurable_const, Filter.Eventually.of_forall hr.feasible,
    hr.gap_integrable, (gap_rate O hp hg ho).trans (tuned_accuracy hp),
    Filter.Eventually.of_forall (fun _ => ⟨rfl, rfl, rfl⟩)⟩

end LongTails.Proofs.ProximalEf21VariantB
