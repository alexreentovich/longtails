import LongTails.Algorithms.ProximalEf21IndependentHomotopy
import LongTails.Proofs.ProximalEf21IndependentMain
import LongTails.Setups.StochasticProximalEf21Independent

noncomputable section

namespace LongTails.Theorems.ProximalEf21IndependentHomotopy

noncomputable def budget :
    (let S := LongTails.Setups.StochasticProximalEf21Independent.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p i =>
  if i = 3 then 0
  else if i = 0 then
    ⌈1152921504606846976 *
      (p.L * p.R ^ 2 / (p.δ * p.ε) +
        Real.sqrt (p.L / p.δ) * p.σ * p.R ^ 2 / (p.ε * Real.sqrt p.ε) +
        p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * p.ε ^ 2) +
        (1 / p.δ + p.σ / (Real.sqrt p.δ * p.L * p.R) +
          p.σ ^ 2 / ((p.workers : ℝ) * p.L ^ 2 * p.R ^ 2)) *
          Real.log (2 + p.H / (p.L * p.R ^ 2)))⌉₊
  else
    ⌈1152921504606846976 *
      (p.L * p.R ^ 2 / (p.δ * p.ε) +
        Real.sqrt (p.L / p.δ) * p.σ * p.R ^ 2 / (p.ε * Real.sqrt p.ε) +
        (1 / p.δ + p.σ / (Real.sqrt p.δ * p.L * p.R)) *
          Real.log (2 + p.H / (p.L * p.R ^ 2)))⌉₊

theorem result : OracleTemplate.Convergence
    LongTails.Setups.StochasticProximalEf21Independent.spec budget := by
  refine ⟨LongTails.Algorithms.ProximalEf21IndependentHomotopy.make, ?_, ?_⟩
  · intro p hp I O hO
    rcases hO with ⟨hg, ho⟩
    change LongTails.Setups.StochasticProximalEf21Independent.spec.successful p I
      (fun ω : LongTails.Setups.StochasticProximalEf21Independent.Randomness p O =>
        LongTails.Algorithms.ProximalEf21IndependentHomotopy.outputWithCounts p O
          (LongTails.Proofs.ProximalEf21IndependentBudgetBridge.budget p) ω.1 ω.2)
      ⟨LongTails.Setups.StochasticProximalEf21Independent.executionMeasure p O, inferInstance⟩
    exact LongTails.Proofs.ProximalEf21IndependentExecution.execute_success O hp hg ho
  · intro p hp
    rfl

end LongTails.Theorems.ProximalEf21IndependentHomotopy
