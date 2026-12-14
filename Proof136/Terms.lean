import Proof136.Stack

namespace Sparse.Stack
open Finset
variable {d k N : ℕ} {I : Type}

abbrev Pin (d : ℕ) := Bool ⊕ Fin d
abbrev Tape (d k : ℕ) := Fin k → Pin d
def plug (ρ : Word d) (p : Pin d) := Sum.elim id ρ p
def bits (ρ : Word d) (v : Tape d k) : Word k := fun i => plug ρ (v i)
def fixed (w : Word k) : Tape d k := fun i => .inl (w i)
def ref : Pin d → E d | .inl b => .lit b | .inr i => .arg i

@[simp] theorem fixedBits (ρ : Word d) (w : Word k) : bits ρ (fixed w) = w := rfl
@[simp] theorem readRef (ρ : Word d) (p : Pin d) : ev ρ (ref p) = .bit (plug ρ p) := by
  cases p <;> rfl
@[simp] theorem refSize (p : Pin d) : size (ref p) = 1 := by cases p <;> rfl

def collect : List (Pin d) → E d
  | [] => .nil
  | i::l => .binary .cons (ref i) (collect l)
def vec (v : Tape d k) := collect (List.ofFn v)
def val (v : Tape d k) : E d := .unary .value (vec v)
def small : ℕ → E d | 0 => .zero | x+1 => .unary .inc (small x)
def literal (k m : ℕ) : E d := val (fixed (fun i : Fin k => m.testBit i.val))

theorem collectSpec (ρ : Word d) (l : List (Pin d)) :
    ev ρ (collect l) = .vec (l.map (plug ρ)) ∧ size (collect l) = 2*l.length+1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    simp [collect,ev,ih.1,ih.2,bop,Cell.v,Cell.b,size]
    omega

@[simp] theorem vecSpec (ρ : Word d) (v : Tape d k) :
    ev ρ (vec v) = .vec (List.ofFn (bits ρ v)) := by
  rw [vec,(collectSpec ρ _).1,List.map_ofFn]; rfl
@[simp] theorem vecSize (v : Tape d k) :
    size (vec v) = 2*k+1 := by
  rw [vec,(collectSpec (fun _ => false) _).2,List.length_ofFn]
@[simp] theorem valSpec (ρ : Word d) (v : Tape d k) :
    ev ρ (val v) = .num (number (bits ρ v)) := by
  rw [val,ev,vecSpec]; rfl
@[simp] theorem valSize (v : Tape d k) : size (val v) = 2*k+2 := by
  rw [val,size,vecSize]
@[simp] theorem smallSpec (ρ : Word d) (k : ℕ) : ev ρ (small k) = .num k := by
  induction k with
  | zero => rfl
  | succ k h => rw [small,ev,h]; rfl
@[simp] theorem smallSize (k : ℕ) : size (small k : E d) = k+1 := by
  induction k <;> simp [small,size, *]
theorem literalSpec (ρ : Word d) (m : ℕ) (h : m < 2^k) :
    ev ρ (literal k m) = .num m := by
  rw [literal,valSpec,fixedBits,number_bits _ h]

@[simp] theorem cellBit (b : Bool) : (Cell.bit b).b = b := rfl
@[simp] theorem cellNum (n : ℕ) : (Cell.num n).n = n := rfl
@[simp] theorem cellVec (v : List Bool) : (Cell.vec v).v = v := rfl

def fold (op : B) (base : E d) (l : List I) (f : I → E d) :=
  l.foldr (fun i a => E.binary op (f i) a) base
def allOf (l : List I) (f : I → E d) := fold .both (.lit true) l f
def anyOf (l : List I) (f : I → E d) := fold .either (.lit false) l f
def sumOf (l : List I) (f : I → E d) := fold .add .zero l f

theorem foldCost (op : B) (base : E d) (l : List I) (f : I → E d)
    (h : ∀ i, size (f i) ≤ N) : size (fold op base l f) ≤ size base + l.length*(N+1) := by
  induction l with
  | nil => simp [fold]
  | cons i l ih =>
    change size (E.binary op (f i) (fold op base l f)) ≤ _
    rw [size,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem allSpec (ρ : Word d) (l : List I) (f : I → E d) :
    (ev ρ (allOf l f)).b = true ↔ ∀ i ∈ l, (ev ρ (f i)).b = true := by
  induction l with
  | nil => simp [allOf,fold,ev,Cell.b]
  | cons i l ih =>
    change (ev ρ (E.binary .both (f i) (allOf l f))).b = true ↔ _
    rw [ev]
    simp only [bop,cellBit,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem anySpec (ρ : Word d) (l : List I) (f : I → E d) :
    (ev ρ (anyOf l f)).b = true ↔ ∃ i ∈ l, (ev ρ (f i)).b = true := by
  induction l with
  | nil => simp [anyOf,fold,ev,Cell.b]
  | cons i l ih =>
    change (ev ρ (E.binary .either (f i) (anyOf l f))).b = true ↔ _
    rw [ev]
    simp only [bop,cellBit,Bool.or_eq_true,ih,List.mem_cons]
    simp [or_and_right,exists_or]

theorem sumSpec (ρ : Word d) (l : List I) (f : I → E d) :
    (ev ρ (sumOf l f)).n = (l.map (fun i => (ev ρ (f i)).n)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (ev ρ (E.binary .add (f i) (sumOf l f))).n = _
    rw [ev]
    simp only [bop,cellNum,ih,List.map_cons,List.sum_cons]

theorem sumFin [Fintype I] [DecidableEq I] (ρ : Word d) (l : List I)
    (hn : l.Nodup) (hm : ∀ i, i ∈ l) (f : I → E d) :
    (ev ρ (sumOf l f)).n = ∑ i, (ev ρ (f i)).n := by
  have h : l.toFinset = univ := by ext; simp [hm]
  rw [sumSpec,← List.sum_toFinset _ hn,h]

end Sparse.Stack
