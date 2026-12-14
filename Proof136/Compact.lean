import Proof136.ShortQuery

namespace Sparse.Short
open Horizon
variable {n s L : ℕ}

def aLen (n s : ℕ) := n + pWidth n (codeLen n s)
def bLen (n s : ℕ) := yWidth n (codeLen n s)
def program (q : Task n (codeLen n s)) :=
  Stack.code (expression q (Stack.first (aLen n s) (bLen n s))
    (Stack.second (aLen n s) (bLen n s)))

def evaluate (q : Task n (codeLen n s)) : Bool :=
  decide (∃ p : Word (aLen n s), ∀ y : Word (bLen n s),
    Stack.runBit (Fin.append p y) (program q) = true)

theorem compiled (q : Task n (codeLen n s)) (h : Shape q) :
    evaluate q = judge (circuits n s) q ∧ (program q).length ≤ programLimit n s ∧
      ∀ i ∈ program q, i < 19+(aLen n s+bLen n s) := by
  refine ⟨?_,(Stack.codeSize _).le.trans (expressionCost _ h _ _),Stack.codeMax _⟩
  apply Bool.eq_iff_iff.mpr
  rw [evaluate,decide_eq_true_eq,checkSpec _ q h]
  simp only [program,aLen,bLen,Stack.runBit,Stack.execCode,expressionSpec _ q h,Stack.firstRead,Stack.secondRead]

def ok (q : Task n L) : Bool :=
  match q with
  | .pick p t r _ => decide (p.log.length ≤ 2*L+1 ∧ p.u ≤ 2^L ∧ p.i ≤ 2^n) &&
      decide (t ≤ 2^n+1 ∧ r.length ≤ L)
  | .point p t => decide (p.log.length ≤ 2*L+1 ∧ p.u ≤ 2^L ∧ p.i ≤ 2^n) &&
      decide (t ≤ 2^n)

theorem okSpec (q : Task n L) : ok q = true ↔ Shape q := by
  cases q <;> simp only [ok,Shape,Bounded,Bool.and_eq_true,decide_eq_true_eq]

def readBody (n s : ℕ) (w : List Bool) : Bool :=
  if w.length = rawLen n (codeLen n s) then
    let q := (fields n (codeLen n s)).get (fun i => w.getD i.val false)
    if ok q then evaluate q else false
  else false

def language (w : List Bool) : Bool :=
  match Tableau.getNat w with
  | none => false
  | some (n,t) => match Tableau.getNat t with
    | none => false
    | some (s,v) => readBody n s v

def bit (n s : ℕ) (q : Task n (codeLen n s)) := language (emit q)

theorem bitSpec (q : Task n (codeLen n s)) (h : Shape q) :
    bit n s q = judge (circuits n s) q := by
  have law (k : ℕ) (v : Word k) : (fun i : Fin k => (List.ofFn v).getD i.val false) = v := by
    funext i
    simp [List.getD,i.isLt]
  have good := shaped q h
  simp only [bit,language,emit,Tableau.getUnary,readBody,List.length_ofFn,if_true,
    law,roundTrip _ h,(okSpec _).mpr good,(compiled _ good).1,normReply]

theorem transport {A : Type} (p : Plan (Task n (codeLen n s)) A)
    (h : Only (judge (circuits n s)) Shape p) :
    play (bit n s) p = play (judge (circuits n s)) p ∧
      Only (bit n s) Shape p := by
  induction p with
  | done => exact ⟨rfl,trivial⟩
  | ask q k ih =>
    rw [Only] at h
    obtain ⟨e,u⟩ := ih _ h.2
    simp only [play,Only,bitSpec _ h.1,e]
    exact ⟨trivial,h.1,u⟩

theorem shortScan (n s : ℕ) (tab : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let p := Horizon.scan (circuits n s) tab i
    play (bit n s) p = prefixState n s tab i ∧ Only (bit n s) Shape p := by
  obtain ⟨_,_,_,_,_,safe⟩ := scanSpec (circuits n s) tab (circuitSeparated n s) i hi
  obtain ⟨e,u⟩ := transport _ safe
  exact ⟨e.trans (runs _ safe).1.symm,u⟩

theorem matrix (q : Task n (codeLen n s)) (h : Shape q) :
    (emit q).length = size n s ∧ (program (norm q)).length ≤ programLimit n s ∧
    (language (emit q) = true ↔ ∃ p : Word (aLen n s), ∀ y : Word (bLen n s),
      Stack.runBit (Fin.append p y) (program (norm q)) = true) := by
  have c := compiled _ (shaped q h)
  refine ⟨sent _,c.2.1,?_⟩
  change bit n s q = true ↔ _
  rw [bitSpec _ h,← normReply (circuits n s) q,← c.1,evaluate,decide_eq_true_eq]

theorem quadraticLength (h : n ≤ codeLen n s) : size n s ≤ 7*(codeLen n s)^2 := by
  have a := minCode n s
  have b := (circuitSize n s).2
  rw [sizeEq]
  nlinarith [Nat.mul_le_mul_left (codeLen n s) h]

end Sparse.Short
