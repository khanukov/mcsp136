import Proof136.Stack

namespace Sparse.Stack
open Tableau
variable {a b n s : ℕ}

def natCode : Code ℕ := ⟨unary,getNat,getUnary⟩
def packProgram (a b : ℕ) (is : List ℕ) :=
  unary a ++ (unary b ++ (sequenceCode natCode).put is)

def runBit {d : ℕ} (ρ : Word d) (is : List ℕ) : Bool :=
  match is.foldl (tick ρ) [] with
  | [v] => v.b
  | _ => false

/- The verifier consumes exactly one raw bit per transition, including
   the version tag. Each block is padded to the full query length. -/
inductive Reader where
  | start
  | left (a : ℕ)
  | right (a b : ℕ)
  | count (a b k : ℕ)
  | ops (a b k i : ℕ) (s : List Cell)
  | failed

def prefixBits {m : ℕ} (a : ℕ) (p : Word m) : Word a :=
  fun i => if h : i.val < m then p ⟨i.val,h⟩ else false

theorem ontoPrefix {m : ℕ} (h : a ≤ m) (x : Word a) : ∃ p : Word m, prefixBits a p = x := by
  refine ⟨prefixBits m x,?_⟩
  funext i
  simp only [prefixBits,dif_pos (lt_of_lt_of_le i.isLt h),dif_pos i.isLt]

variable {m : ℕ} (p y : Word m)
def transition : Reader → Bool → Reader
  | .start, true => .left 0
  | .left a,true => .left (a+1)
  | .left a,false => .right a 0
  | .right a b,true => .right a (b+1)
  | .right a b,false => .count a b 0
  | .count a b k,true => .count a b (k+1)
  | .count a b k,false => .ops a b k 0 []
  | .ops a b (k+1) i s,true => .ops a b (k+1) (i+1) s
  | .ops a b (k+1) i s,false =>
    .ops a b k 0 (tick (Fin.append (prefixBits a p) (prefixBits b y)) s i)
  | _,_ => .failed

def verdict : Reader → Bool
  | .ops _ _ 0 0 [v] => v.b
  | _ => false

def checkWord (w : List Bool) (p y : Word w.length) :=
  verdict (w.foldl (transition p y) .start)

def fixedLanguage (w : List Bool) : Bool :=
  decide (∃ p : Word w.length, ∀ y : Word w.length, checkWord w p y = true)

theorem scanNat (f : Reader → Bool → Reader) (u : ℕ → Reader)
    (h : ∀ i, f (u i) true = u (i+1)) (j k : ℕ) :
    (unary k).foldl f (u j) = f (u (j+k)) false := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [unary,List.replicate_succ,List.cons_append,List.foldl_cons,h]
    change (unary k).foldl f (u (j+1)) = _
    rw [ih,show j+1+k=j+(k+1) by omega]

theorem scanOps (a b : ℕ) (is : List ℕ) (s : List Cell) :
    (is.flatMap natCode.put).foldl (transition p y) (.ops a b is.length 0 s) =
      .ops a b 0 0 (is.foldl (tick (Fin.append (prefixBits a p) (prefixBits b y))) s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.foldl_append,List.length_cons]
    have z := scanNat (transition p y) (fun t => .ops a b (l.length+1) t s) (fun _ => rfl) 0 i
    rw [Nat.zero_add] at z
    simp only [natCode,z]
    exact ih _

theorem scanProgram (a b : ℕ) (is : List ℕ) :
    verdict ((true :: packProgram a b is).foldl (transition p y) .start) =
      runBit (Fin.append (prefixBits a p) (prefixBits b y)) is := by
  change verdict ((unary a ++ (unary b ++ (unary is.length ++ is.flatMap natCode.put))).foldl
    (transition p y) (.left 0)) = _
  rw [List.foldl_append,scanNat _ Reader.left (fun _ => rfl),Nat.zero_add,transition,
      List.foldl_append,scanNat _ (Reader.right a) (fun _ => rfl),Nat.zero_add,transition,
      List.foldl_append,scanNat _ (Reader.count a b) (fun _ => rfl),Nat.zero_add,transition,
      scanOps]
  unfold runBit
  generalize List.foldl _ _ is = st
  cases st with
  | nil => rfl
  | cons v vs => cases vs <;> rfl

theorem programTruth (a b : ℕ) (is : List ℕ) :
    fixedLanguage (true :: packProgram a b is) = true ↔
      ∃ x : Word a, ∀ z : Word b, runBit (Fin.append x z) is = true := by
  have h : a+b ≤ (true :: packProgram a b is).length := by
    simp [packProgram,unary]; omega
  simp only [fixedLanguage,decide_eq_true_eq,checkWord,scanProgram]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨prefixBits a p,fun z => ?_⟩
    obtain ⟨y,hy⟩ := ontoPrefix ((Nat.le_add_left b a).trans h) z
    rw [← hy]
    exact hp y
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp⟩ := ontoPrefix ((Nat.le_add_right a b).trans h) x
    refine ⟨p,fun y => ?_⟩
    rw [hp]
    exact hx _

end Sparse.Stack
