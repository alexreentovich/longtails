import LongTails.Algorithms.ProximalEf21VariantB
import LongTails.Proofs.ProximalEf21VariantBSuccess
import LongTails.Setups.StochasticProximalEf21VariantB

noncomputable section

namespace LongTails.Theorems.ProximalEf21VariantB

noncomputable def budget : (let S := LongTails.Setups.StochasticProximalEf21VariantB.spec; S.Params → Fin S.numOracles → ℕ) := fun p i => if i = 0 then ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊ * max 1 ⌈256 * p.σ ^ 2 * p.R ^ 2 / ((p.workers : ℝ) * ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊ * p.ε ^ 2)⌉₊ else if i = 1 then ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊ * ⌈Real.log (64 * (p.workers : ℝ)) / p.δ⌉₊ + ⌈Real.log (1 + p.H / (p.L * p.R ^ 2)) / p.δ⌉₊ else if i = 2 then ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊ else 0

theorem result : OracleTemplate.Convergence
    LongTails.Setups.StochasticProximalEf21VariantB.spec budget := by
  refine ⟨LongTails.Algorithms.ProximalEf21VariantB.make, ?_, ?_⟩
  · intro p hp I O hO
    rcases hO with ⟨hg, ho⟩
    change LongTails.Setups.StochasticProximalEf21VariantB.spec.successful p I
      (fun ω : LongTails.Setups.StochasticProximalEf21Independent.Randomness p O =>
        LongTails.Algorithms.ProximalEf21VariantB.outputWithCounts p O
          (LongTails.Setups.StochasticProximalEf21VariantB.calls p) ω.1 ω.2)
      ⟨LongTails.Setups.StochasticProximalEf21Independent.executionMeasure p O, inferInstance⟩
    exact LongTails.Proofs.ProximalEf21VariantB.execute_success O hp hg ho
  · intro p hp
    rfl

end LongTails.Theorems.ProximalEf21VariantB
