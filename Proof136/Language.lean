import Proof136.Query

/- One decision problem independent of the input machine and of MCSP.
   Arity fields give the literal indices their ranges. -/
namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1

structure Question where
  fixed : Nat
  guesses : Nat
  challenges : Nat
  aux : Nat
  bad : CNF (Fin (fixed+(guesses+challenges)+aux))

def truth (q : Question) := trueQBF q.fixed q.guesses q.challenges q.aux q.bad

instance (q : Question) : Decidable (truth q) := by
  unfold truth trueQBF sat holds
  infer_instance

def answer (q : Question) : Bool := decide (truth q)

variable (M : UniformTM) (e a j : Nat) {k : Nat} (w : Bitstring k)

def question : Question :=
  let N := k+(a+j)
  let B := polyClock e N
  ⟨k,a,j,traceBits M N B,formula M B a j w false⟩

theorem questionSpec : answer (question M e a j w) = true ↔
    ∃ p : Bitstring a, ∀ y : Bitstring j,
      AcceptsWithin M (polyClock e (k+(a+j))) (Fin.append w (Fin.append p y)) := by
  rw [answer,decide_eq_true_eq]
  exact qbfSpec M _ a j w

theorem questionBound :
    let N := k+(a+j)
    let B := polyClock e N
    let q := question M e a j w
    q.fixed + (q.guesses + q.challenges) + q.aux = N + (B+1)*width M N B ∧
    bounded q.bad (k + clauses M N B) :=
  ⟨rfl,formulaBound M _ a j w false⟩

/-- The same control and exponent must serve all lengths. -/
theorem uniformReduction (L : Language) (h : UniformP L) :
    ∃ A : UniformTM, ∃ c : Nat, ∀ k a j (w : Bitstring k),
      answer (question A c a j w) = true ↔
        ∃ p : Bitstring a, ∀ y : Bitstring j,
          L (k+(a+j)) (Fin.append w (Fin.append p y)) = true := by
  obtain ⟨A,c,d⟩ := h
  refine ⟨A,c,?_⟩
  intro k a j w
  rw [questionSpec]
  exact exists_congr fun p => forall_congr' fun y => decidesAccept _ _ _ (d _ _)

end Sparse.Tableau
