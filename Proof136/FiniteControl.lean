import Proof136.Query
import Proof136.Binary

/- Any finite predicate can be realized by a separate control for each
   input width. This construction spends exponentially many states.
   Its purpose is to instantiate the compiler and delimit the uniformity gap. -/
namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1
variable {n : Nat}

def wordIndex (n : Nat) : Word n ≃ Fin (2^n) where
  toFun := addrD n
  invFun v := fun i => v.val.testBit i.val
  right_inv v := Fin.ext (number_bits _ v.isLt)
  left_inv x := by
    funext i
    change (BitVec.ofBoolListLE (List.ofFn x)).toNat.testBit i.val = x i
    rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE]
    simp only [List.getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def states (n : Nat) := 2 + (n+1)*2^n
abbrev Control (n : Nat) := Bool ⊕ (Fin (n+1) × Word n)
def stateID (n : Nat) : Control n ≃ Fin (states n) :=
  let work := (Equiv.prodCongr (Equiv.refl (Fin (n+1))) (wordIndex n)).trans finProdFinEquiv
  (Equiv.sumCongr finTwoEquiv.symm work).trans finSumFinEquiv

variable (f : Word n → Bool)

def advance : Control n → Option Bool → Control n
  | .inl b, _ => .inl b
  | .inr (_,w), none => .inl (f w)
  | .inr (k,w), some b =>
    if h : k.val < n then
      .inr (⟨k.val+1,by omega⟩,fun i => if i.val = k.val then b else w i)
    else .inl false

def finiteMachine : UniformTM where
  stateCount := states n
  start := stateID n (.inr (0,fun _ => false))
  accept := stateID n (.inl true)
  reject := stateID n (.inl false)
  accept_ne_reject := by simp
  rawStep v s := (stateID n (advance f ((stateID n).symm v) s),s,.right)

theorem activeStep (k : Fin (n+1)) (w : Word n) (s : Option Bool) :
    (finiteMachine f).step (stateID n (.inr (k,w))) s =
      (stateID n (advance f (.inr (k,w)) s),s,.right) := by
  simp [UniformTM.step,finiteMachine]

variable (x : Word n)
def snapshot (k : Nat) (h : k ≤ n) : Config (states n) n (n+1) where
  state := stateID n (.inr (⟨k,by omega⟩,fun i => if i.val < k then x i else false))
  head := ⟨k,by unfold tapeLength; omega⟩
  tape := (initialConfig (finiteMachine f) (n+1) x).tape

theorem snapshots (k : Nat) (h : k ≤ n) :
    (finiteMachine f).run k (initialConfig (finiteMachine f) (n+1) x) = snapshot f x k h := by
  induction k with
  | zero => simp [UniformTM.run,snapshot,initialConfig,finiteMachine]
  | succ k ih =>
    have hk : k < n := h
    have eq : (fun i : Fin n => if i.val = k then x ⟨k,hk⟩ else
        if i.val < k then x i else false) =
        (fun i => if i.val < k+1 then x i else false) := by
      funext i
      by_cases e : i.val = k
      · have hi : i = ⟨k,hk⟩ := Fin.ext e
        subst i
        simp
      · have lt : i.val < k+1 ↔ i.val < k := by omega
        simp [lt,e]
    rw [UniformTM.run,ih (by omega)]
    simp only [UniformTM.stepConfig,snapshot,activeStep]
    have hcell : k+1 < tapeLength n (n+1) := by unfold tapeLength; omega
    have fix (a : Fin (tapeLength n (n+1)) → Option Bool) (i : Fin (tapeLength n (n+1))) :
        (fun j => if j = i then a i else a j) = a := by
      funext j
      split
      · next hji => rw [hji]
      · rfl
    rw [fix]
    simp only [moveHead,hcell,dif_pos,initialConfig,hk,advance,eq]

theorem finiteDecides :
    DecidesWithin (finiteMachine f) (polyClock 1 n) x (f x) := by
  rw [polyClock_exponent_one,← decidesAt_budget_iff_decidesWithin]
  have last : ((finiteMachine f).run (n+1) (initialConfig (finiteMachine f) (n+1) x)).state =
      stateID n (.inl (f x)) := by
    rw [UniformTM.run,snapshots f x n le_rfl]
    simp only [UniformTM.stepConfig,snapshot,activeStep]
    simp [initialConfig,advance]
  cases e : f x
  · change ((finiteMachine f).run (n+1) (initialConfig (finiteMachine f) (n+1) x)).state =
      stateID n (.inl false)
    rw [last,e]
  · change ((finiteMachine f).run (n+1) (initialConfig (finiteMachine f) (n+1) x)).state =
      stateID n (.inl true)
    rw [last,e]

end Sparse.Tableau
