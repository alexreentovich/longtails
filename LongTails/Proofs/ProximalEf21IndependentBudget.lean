import LongTails.Proofs.ProximalEf21IndependentTuning

noncomputable section

namespace LongTails.Proofs.ProximalEf21IndependentBudgetBridge

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Proofs.ProximalEf21IndependentCountedBudget

noncomputable def budget :
    (let S := LongTails.Setups.StochasticProximalEf21Independent.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p i =>
  if i = 3 then 0
  else if i = 0 then sampleBudget p.workers p.L p.R p.σ p.δ p.H p.ε
  else roundBudget p.L p.R p.σ p.δ p.H p.ε

lemma executionStep_eq (p : Params) (s : ℕ) :
    executionStep p s = gamma p.L p.R p.σ p.δ s := rfl

lemma regularization_eq (p : Params) (s : ℕ) :
    regularization p s = mu p.L s := rfl

lemma finalStage_eq (p : Params) :
    finalStage p = lastStage p.L p.R p.ε := rfl

lemma batchSize_eq (p : Params) (s : ℕ) :
    batchSize p s = batches p.workers p.L p.R p.σ p.δ s := rfl

lemma stageLength_eq (p : Params) (s : ℕ) :
    stageLength p s = ProximalEf21IndependentCountedBudget.length p.L p.R p.σ p.δ p.H s := rfl

lemma iterationCount_eq (p : Params) :
    iterationCount p = rounds p.L p.R p.σ p.δ p.H p.ε := rfl

lemma samplesPerWorker_eq (p : Params) :
    samplesPerWorker p = samples p.workers p.L p.R p.σ p.δ p.H p.ε := rfl

lemma oracle_budget_sufficient (p : Params)
    (hp : LongTails.Setups.StochasticProximalEf21Independent.spec.valid p) :
    samplesPerWorker p ≤ budget p 0 ∧
    iterationCount p ≤ budget p 1 ∧
    iterationCount p ≤ budget p 2 ∧
    budget p 3 = 0 := by
  rcases hp with ⟨hn, hL, hR, hσ, hδ, hδ1, hε, hεL, hH⟩
  have hs := counted_sample_budget (n := p.workers) (σ := p.σ)
    hn hL hR hσ hδ hδ1 hH hε hεL
  have ht := counted_round_budget (σ := p.σ) hL hR hσ hδ hδ1 hH hε hεL
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [samplesPerWorker_eq, budget] using hs
  · simpa [iterationCount_eq, budget] using ht
  · simpa [iterationCount_eq, budget] using ht
  · simp [budget]

lemma all_worker_costs (p : Params)
    (hp : LongTails.Setups.StochasticProximalEf21Independent.spec.valid p) :
    allWorkerSamples p ≤ p.workers * budget p 0 ∧
    allWorkerMessages p ≤ p.workers * budget p 1 := by
  obtain ⟨hs, ht, _, _⟩ := oracle_budget_sufficient p hp
  exact ⟨Nat.mul_le_mul_left p.workers hs, Nat.mul_le_mul_left p.workers ht⟩

end LongTails.Proofs.ProximalEf21IndependentBudgetBridge

end
