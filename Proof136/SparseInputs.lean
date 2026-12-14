import Proof136.Grid

namespace Sparse.Horizon
open Finset
variable {n s L : ℕ}

def Separated (D : Instance n L) :=
  ∀ (g c : Word L) (x : Addr n), (∀ y : Addr n, y.val < x.val → D.eval g y = D.eval c y) →
    D.eval g x ≠ D.eval c x → Eligible L x

def touches (g : Net s) : Finset ℕ := univ.image g

theorem inTouches (g : Net s) (i : Fin (slots s)) : g i ∈ touches g :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem untouched (g : Net s) (x y : Addr n) (j : Fin n) (h : j.val+2 ∉ touches g)
    (same : ∀ i ≠ j.val, x.val.testBit i = y.val.testBit i) (k : ℕ) :
    (wires g x k).length = (wires g y k).length ∧
    ∀ a, a ∈ touches g → (wires g x k).getD a false = (wires g y k).getD a false := by
  induction k with
  | zero =>
    refine ⟨by simp [wires],?_⟩
    intro a ha
    match a with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have ne : i ≠ j.val := fun e => h (e ▸ ha)
      simp only [wires,List.getD,List.getElem?_append,List.length_cons,List.length_nil,
        Nat.not_lt.mpr (Nat.le_add_left 2 i),if_false,Nat.add_sub_cancel,List.getElem?_ofFn,
        same i ne]
  | succ k ih =>
    rw [wires,wires]
    split
    · rename_i lt
      split
      · let i : Fin s := ⟨k,lt⟩
        have l := ih.2 (lhs g i) (inTouches _ _)
        have r := ih.2 (rhs g i) (inTouches _ _)
        refine ⟨by simp [ih.1],?_⟩
        intro a ha
        simp only [show (⟨k,lt⟩ : Fin s) = i from rfl,l,r]
        simp only [List.getD,List.getElem?_append,ih.1]
        split
        · exact ih.2 _ ha
        · rfl
      · exact ih
    · exact ih

theorem deleteOne (x : Addr n) (j : Fin n) (hj : x.val.testBit j.val = true) :
    ∃ y : Addr n, y.val < x.val ∧ ∀ i ≠ j.val, x.val.testBit i = y.val.testBit i := by
  let z := x.val ^^^ (2^j.val)
  have eq (i) (ne : i ≠ j.val) : x.val.testBit i = z.testBit i := by
    simp [z,Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm ne]
  have off : z.testBit j.val = false := by simp [z,Nat.testBit_xor,hj]
  have le : z ≤ x.val := by
    apply Nat.le_of_testBit
    intro i hi
    by_cases e : i = j.val
    · exact e.symm ▸ hj
    · exact (eq i e).trans hi
  have lt : z < x.val := lt_of_le_of_ne le (by
    intro e; rw [e,hj] at off; contradiction)
  exact ⟨⟨z,lt.trans x.isLt⟩,lt,eq⟩

theorem firstBit (g c : Net s) (x : Addr n)
    (past : ∀ y : Addr n, y.val < x.val → computes g y = computes c y)
    (diff : computes g x ≠ computes c x) :
    (ones n x.val).card ≤ 2*slots s := by
  have sub (j : Fin n) (hj : j ∈ ones n x.val) : j.val+2 ∈ touches g ∪ touches c := by
    obtain ⟨y,lt,eq⟩ := deleteOne x j (mem_filter.mp hj).2
    by_contra h
    have ng : j.val+2 ∉ touches g := fun m => h (mem_union_left _ m)
    have nc : j.val+2 ∉ touches c := fun m => h (mem_union_right _ m)
    have a : computes g x = computes g y :=
      (untouched g x y j ng eq s).2 (output g) (inTouches _ _)
    have b : computes c x = computes c y :=
      (untouched c x y j nc eq s).2 (output c) (inTouches _ _)
    exact diff (a.trans ((past _ lt).trans b.symm))
  have size (v : Net s) : (touches v).card ≤ slots s := by
    simpa using (card_image_le (s := univ) (f := v))
  have inj : Set.InjOn (fun j : Fin n => j.val+2) ↑(ones n x.val) := by
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  exact (card_le_card_of_injOn _ sub inj).trans
    ((card_union_le _ _).trans ((Nat.add_le_add (size g) (size c)).trans_eq (two_mul _).symm))

theorem circuitSeparated (n s : ℕ) : Separated (circuits n s) := by
  intro g c x h d
  unfold Eligible quota
  split
  · simpa using card_filter_le (univ : Finset (Fin n)) (fun j => x.val.testBit j.val = true)
  · have w : width n 0 ≤ width n s := by
      have b : 2^((n+0+2).log2) ≤ n+0+2 := Nat.log2_self_le (by omega)
      have a := @Nat.lt_log2_self (n+s+2)
      unfold width
      by_contra! ge
      have u := Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide)
        (show (n+s+2).log2+1 ≤ (n+0+2).log2 by omega)
      omega
    apply (firstBit (parse n s g) (parse n s c) x h d).trans
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      (Nat.mul_le_mul_left _ w))

end Sparse.Horizon
