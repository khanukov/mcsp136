import Proof136.Synthesis

namespace Sparse
/-- Count, output, then triples (tag,left,right). -/
def slots (s : ℕ) := 3*s+2
def width (n s : ℕ) := (n+s+2).log2+1
def codeLen (n s : ℕ) := slots s * width n s
abbrev Net (s : ℕ) := Fin (slots s) → ℕ

def pack (n s : ℕ) (g : Net s) : Word (codeLen n s) := fun i =>
  let j : Fin (slots s) × Fin (width n s) := finProdFinEquiv.symm i
  (g j.1).testBit j.2.val

def parse (n s : ℕ) (c : Word (codeLen n s)) : Net s := fun i =>
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin (width n s) => c (finProdFinEquiv (i,j))))).toNat

theorem parsePack (n s : ℕ) (g : Net s) (h : ∀ i, g i ≤ n+s+2) :
    parse n s (pack n s g) = g := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro j
  unfold parse
  rw [BitVec.testBit_toNat, BitVec.getLsb_ofBoolListLE]
  by_cases hj : j < width n s
  · simp only [List.getD,List.getElem?_ofFn,dif_pos hj,Option.getD_some,pack,Equiv.symm_apply_apply]
  · have bound : g i < 2^j := lt_of_lt_of_le
      ((h i).trans_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))
    simp only [List.getD,List.getElem?_ofFn,dif_neg hj,Option.getD_none,Nat.testBit_lt_two_pow bound]

variable {n s : ℕ}

def gates (g : Net s) := g ⟨0,by unfold slots; omega⟩
def output (g : Net s) := g ⟨1,by unfold slots; omega⟩
def tag (g : Net s) (i : Fin s) := g ⟨3*i.val+2,by unfold slots; omega⟩
def lhs (g : Net s) (i : Fin s) := g ⟨3*i.val+3,by unfold slots; omega⟩
def rhs (g : Net s) (i : Fin s) := g ⟨3*i.val+4,by unfold slots; omega⟩

def legal (n : ℕ) (g : Net s) : Bool :=
  decide ((∀ i, g i ≤ n+s+2) ∧ gates g ≤ s ∧ output g < n+2+gates g ∧
    ∀ i : Fin s, if i.val < gates g then
      tag g i < 3 ∧ lhs g i < n+2+i.val ∧ rhs g i < n+2+i.val ∧
        (tag g i = 2 → rhs g i = 0)
    else tag g i = 0 ∧ lhs g i = 0 ∧ rhs g i = 0)

def wires (g : Net s) (x : Addr n) : ℕ → List Bool
  | 0 => [false,true] ++ List.ofFn (fun j : Fin n => x.val.testBit j.val)
  | k+1 =>
    let v := wires g x k
    if h : k < s then
      if k < gates g then
        let i : Fin s := ⟨k,h⟩
        let a := v.getD (lhs g i) false
        let b := v.getD (rhs g i) false
        v ++ [if tag g i = 0 then a && b else if tag g i = 1 then a || b else !a]
      else v
    else v

def computes (g : Net s) (x : Addr n) := (wires g x s).getD (output g) false
def circuits (n s : ℕ) : Instance n (codeLen n s) :=
  ⟨fun c => legal n (parse n s c),fun c => computes (parse n s c)⟩

theorem coverage (g : Net s) (h : legal n g = true) :
    parse n s (pack n s g) = g := by
  unfold legal at h
  exact parsePack _ _ _ (of_decide_eq_true h).1

theorem wireCount (g : Net s) (x : Addr n) (k : ℕ) (hk : k ≤ s) :
    (wires g x k).length = n+2+min k (gates g) := by
  induction k with
  | zero => simp [wires]
  | succ k ih =>
    rw [wires]
    have le : k < s := hk
    simp only [dif_pos le]
    split <;> simp [ih (by omega)] <;> omega
end Sparse
