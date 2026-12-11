import LongTails.Proofs.ProximalEf21VariantBTrace

open OracleTemplate
open scoped BigOperators

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21IndependentExecution (runWithBudget executeWithTrace_eq_runWithBudget)

variable {p : Params} (O : Oracle (Query p) (Reply p) 4)

private def remaining (a b c : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else 0

private def resume (ω : Randomness p O) (a b c : ℕ) (s : BState p) (h : History p) :
    Output p × History p :=
  runWithBudget (fun h q => response O h q ω.2)
    (LongTails.Setups.StochasticProximalEf21VariantB.method p) (a + b + c) h (remaining a b c) s

private lemma spend (ω : Randomness p O) (a b c a' b' c' : ℕ)
    (s : BState p) (h : History p) (q : Fin 4 × Query p)
    (hquery : request s = q) (hf : a + b + c = a' + b' + c' + 1)
    (hcost : remaining a b c q.1 ≠ 0)
    (hupd : Function.update (remaining a b c) q.1
      (remaining a b c q.1 - 1) = remaining a' b' c') :
    resume O ω a b c s h =
    resume O ω a' b' c' (receive s (response O h q ω.2))
      (appendReply h q (response O h q ω.2)) := by
  unfold resume
  rw [hf]
  change (if remaining a b c (request s).1 = 0 then (finish s, h) else
    runWithBudget (fun h q => response O h q ω.2)
      (LongTails.Setups.StochasticProximalEf21VariantB.method p) (a' + b' + c')
      (appendReply h (request s) (response O h (request s) ω.2))
      (Function.update (remaining a b c) (request s).1
        (remaining a b c (request s).1 - 1))
      (receive s (response O h (request s) ω.2))) = _
  rw [hquery, ite_eq_right hcost, hupd]

private def sumAt (k : ℕ) (s : NodePath O) (ω : Randomness p O) (j : ℕ) :
    WorkerVectors p :=
  fun i => ∑ l ∈ Finset.range j,
    rawSample O (fun w => (s w).hist) (fun w => y k (s w)) l i ω

private def ready (k : ℕ) (s : Node p) : BState p :=
  ⟨k, 0, 0, s.x, s.u, s.h, s.e, 0⟩

private def sampling (k : ℕ) (s : NodePath O) (ω : Randomness p O) (j : ℕ) :
    BState p :=
  ⟨k, j, 0, (s ω).x, (s ω).u, (s ω).h, (s ω).e, sumAt O k s ω j⟩

private def histAt (k : ℕ) (s : NodePath O) (ω : Randomness p O) (j : ℕ) : History p :=
  batchHistory O (fun w => (s w).hist) (fun w => y k (s w)) j ω

private def correcting (k : ℕ) (s : NodePath O) (ω : Randomness p O) (r : ℕ) :
    BState p :=
  ⟨k, B p, r, (s ω).x, (s ω).u, (compressed O k s r ω).1,
    (s ω).e, sumAt O k s ω (B p)⟩

private lemma estimate_eq (k : ℕ) (s : NodePath O) (ω : Randomness p O) (r : ℕ) :
    estimate (correcting O k s ω r) = batch O k s ω := by
  funext i
  simp only [estimate, correcting, sumAt, batch]
  rw [← Fin.sum_univ_eq_sum_range]

private lemma sampling_succ (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (j a b c : ℕ) (hj : j < B p) :
    resume O ω (a + 1) b c (sampling O k s ω j) (histAt O k s ω j) =
    resume O ω a b c (sampling O k s ω (j + 1)) (histAt O k s ω (j + 1)) := by
  let q : Fin 4 × Query p := (0, (y k (s ω), 0))
  have hq : request (sampling O k s ω j) = q := by
    simp only [request, sampling, hj, ite_true]
    rfl
  rw [spend O ω (a+1) b c a b c _ _ q hq (by omega)
    (by simp [q, remaining]) (by funext i; fin_cases i <;> simp [q, remaining])]
  have hs : sumAt O k s ω j + (response O (histAt O k s ω j) q ω.2).2 =
      sumAt O k s ω (j + 1) := by
    funext i
    simp only [sumAt, Pi.add_apply, Finset.sum_range_succ]
    rfl
  simp only [receive, sampling, hj, ite_true, hs]
  rfl

private lemma sample_all (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (j : ℕ) (hj : j ≤ B p) (a b c : ℕ) :
    resume O ω (a + j) b c (ready k (s ω)) (s ω).hist =
    resume O ω a b c (sampling O k s ω j) (histAt O k s ω j) := by
  induction j generalizing a with
  | zero =>
    have hs : sumAt O k s ω 0 = 0 := by funext i; simp [sumAt]
    simp only [sampling, hs, Nat.add_zero]
    rfl
  | succ j ih =>
    rw [show a + (j + 1) = a + 1 + j by omega, ih (by omega) (a+1)]
    exact sampling_succ O k s ω j a b c (by omega)

private lemma correcting_succ (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (r a b c : ℕ) (hr : r < depth p k) :
    resume O ω a (b + 1) c (correcting O k s ω r) (compressed O k s r ω).2 =
    resume O ω a b c (correcting O k s ω (r + 1)) (compressed O k s (r + 1) ω).2 := by
  let q : Fin 4 × Query p := (1, (0, (target O k s ω - (compressed O k s r ω).1, 0)))
  have hq : request (correcting O k s ω r) = q := by
    rw [request, ite_eq_right (show ¬(correcting O k s ω r).j < B p from lt_irrefl _),
      ite_eq_left (show (correcting O k s ω r).r < depth p (correcting O k s ω r).k from hr),
      estimate_eq]
    rfl
  rw [spend O ω a (b+1) c a b c _ _ q hq (by omega)
    (by simp [q, remaining]) (by funext i; fin_cases i <;> simp [q, remaining])]
  simp only [receive, correcting, lt_irrefl, ite_false, hr, ite_true]
  rfl

private lemma correct_all (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (r : ℕ) (hr : r ≤ depth p k) (a b c : ℕ) :
    resume O ω a (b + r) c (sampling O k s ω (B p)) (histAt O k s ω (B p)) =
    resume O ω a b c (correcting O k s ω r) (compressed O k s r ω).2 := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih =>
    rw [show b + (r + 1) = b + 1 + r by omega, ih (by omega) (b+1)]
    exact correcting_succ O k s ω r a b c (by omega)

private lemma prox_call (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (a b c : ℕ) :
    resume O ω a b (c+1) (correcting O k s ω (depth p k))
      (compressed O k s (depth p k) ω).2 =
    resume O ω a b c (ready (k+1) (step O k s ω)) (step O k s ω).hist := by
  have hq : request (correcting O k s ω (depth p k)) = proxQuery O k s ω := by
    simp only [request, correcting, lt_irrefl, ite_false]
    rfl
  rw [spend O ω a b (c+1) a b c _ _ _ hq (by omega)
    (by simp [proxQuery, remaining])
    (by funext i; fin_cases i <;> simp [proxQuery, remaining])]
  let state := correcting O k s ω (depth p k)
  have hj : ¬state.j < B p := lt_irrefl _
  have hr : ¬state.r < depth p state.k := lt_irrefl _
  rw [receive, ite_eq_right hj, ite_eq_right hr, estimate_eq]
  rfl

private lemma iteration (k : ℕ) (s : NodePath O) (ω : Randomness p O)
    (a b c : ℕ) :
    resume O ω (a + B p) (b + depth p k) (c+1) (ready k (s ω)) (s ω).hist =
    resume O ω a b c (ready (k+1) (step O k s ω)) (step O k s ω).hist := by
  rw [sample_all O k s ω (B p) le_rfl, correct_all O k s ω (depth p k) le_rfl,
    prox_call]

private def countComp (p : Params) (k : ℕ) : ℕ :=
  k * D p + if k = 0 then 0 else D0 p

private lemma countComp_succ (p : Params) (k : ℕ) :
    countComp p (k + 1) = countComp p k + depth p k := by
  simp only [countComp, depth, Nat.add_mul, Nat.one_mul, Nat.succ_ne_zero, ite_false]
  split <;> omega

private lemma unroll (ω : Randomness p O) (k a b c : ℕ) :
    resume O ω (a + k * B p) (b + countComp p k) (c + k) (start p ω.1) [] =
    resume O ω a b c (ready k (run O k ω)) (run O k ω).hist := by
  induction k generalizing a b c with
  | zero =>
    simp only [Nat.zero_mul, countComp, ite_true, Nat.add_zero]
    rfl
  | succ k ih =>
    rw [countComp_succ, Nat.succ_mul,
      show a + (k * B p + B p) = a + B p + k * B p by omega,
      show b + (countComp p k + depth p k) = b + depth p k + countComp p k by omega,
      show c + (k + 1) = c + 1 + k by omega, ih]
    exact iteration O k (run O k) ω a b c

lemma executeWithTrace_eq (hT : 0 < T p) (ω : Randomness p O) :
    executeWithTrace O (LongTails.Setups.StochasticProximalEf21VariantB.method p)
        (calls p) ω.1 ω.2 =
      (((run O (T p) ω).x, T p * B p, T p * D p + D0 p, T p), (run O (T p) ω).hist) := by
  have hb : calls p = remaining (T p * B p) (countComp p (T p)) (T p) := by
    funext i
    simp only [calls, remaining, countComp, ite_eq_right (ne_of_gt hT)]
  have hf : (∑ i, calls p i) = T p * B p + countComp p (T p) + T p := by
    rw [hb]
    simp [Fin.sum_univ_succ, remaining, Nat.add_assoc]
  refine (executeWithTrace_eq_runWithBudget O
    (LongTails.Setups.StochasticProximalEf21VariantB.method p) (calls p) ω.1 ω.2).trans ?_
  rw [hf, hb]
  have he := unroll O ω (T p) 0 0 0
  simp only [Nat.zero_add] at he
  refine he.trans ?_
  change (finish (ready (T p) (run O (T p) ω)), (run O (T p) ω).hist) = _
  simp only [finish, ready, Nat.add_zero, ne_of_gt hT, ite_false]

lemma execute_eq (hT : 0 < T p) (ω : Randomness p O) :
    execute O (LongTails.Setups.StochasticProximalEf21VariantB.method p)
        (calls p) ω.1 ω.2 =
      ((run O (T p) ω).x, T p * B p, T p * D p + D0 p, T p) :=
  congrArg Prod.fst (executeWithTrace_eq O hT ω)

end LongTails.Proofs.ProximalEf21VariantB
