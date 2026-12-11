import LongTails.Proofs.ProximalEf21IndependentRun
import LongTails.Setups.StochasticProximalEf21VariantB

open OracleTemplate
open scoped BigOperators

noncomputable section

namespace LongTails.Proofs.ProximalEf21VariantB

open LongTails.Setups.StochasticProximalEf21Independent
open LongTails.Setups.StochasticProximalEf21VariantB
open LongTails.Proofs.ProximalEf21IndependentOracleTrace
open LongTails.Proofs.ProximalEf21Averages

variable {p : Params} (O : Oracle (Query p) (Reply p) 4)

structure Node (p : Params) where
  x : Point p
  u : Point p
  h : WorkerVectors p
  e : WorkerVectors p
  hist : History p

abbrev NodePath := Randomness p O → Node p

def y (k : ℕ) (s : Node p) : Point p :=
  (1 - 1 / t k) • s.x + (1 / t k) • s.u

def batch (k : ℕ) (s : NodePath O) (ω : Randomness p O) : WorkerVectors p :=
  fun i => (B p : ℝ)⁻¹ • ∑ j : Fin (B p),
    rawSample O (fun w => (s w).hist) (fun w => y k (s w)) j.val i ω

def target (k : ℕ) (s : NodePath O) (ω : Randomness p O) : WorkerVectors p :=
  fun i => batch O k s ω i + (1 / t k) • (s ω).e i

def compressed (k : ℕ) (s : NodePath O) :
    ℕ → Randomness p O → WorkerVectors p × History p
  | 0 => fun ω =>
    ((s ω).h, batchHistory O (fun w => (s w).hist) (fun w => y k (s w)) (B p) ω)
  | j + 1 => fun ω =>
    let a := compressed k s j ω
    let q : Fin 4 × Query p := (1, (0, (target O k s ω - a.1, 0)))
    let r := response O a.2 q ω.2
    (a.1 + r.2, appendReply a.2 q r)

def proxQuery (k : ℕ) (s : NodePath O) (ω : Randomness p O) : Fin 4 × Query p :=
  (2, (y k (s ω) - (1 / ell p) • workerMean (compressed O k s (depth p k) ω).1, (0, 1 / ell p)))

def proxReply (k : ℕ) (s : NodePath O) (ω : Randomness p O) : Reply p :=
  response O (compressed O k s (depth p k) ω).2 (proxQuery O k s ω) ω.2

def step (k : ℕ) (s : NodePath O) (ω : Randomness p O) : Node p :=
  let a := proxReply O k s ω
  let c := compressed O k s (depth p k) ω
  ⟨a.1, t k • a.1 - (t k - 1) • (s ω).x, c.1,
    fun i => (s ω).e i + t k • (batch O k s ω i - c.1 i),
    appendReply c.2 (proxQuery O k s ω) a⟩

def run : ℕ → NodePath O
  | 0 => fun ω => ⟨p.x0, p.x0, ω.1.2, 0, []⟩
  | k + 1 => step O k (run k)

end LongTails.Proofs.ProximalEf21VariantB
