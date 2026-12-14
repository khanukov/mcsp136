import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Simultaneous isolation via modular subset sums. All counting is finite. -/
namespace Sparse
open Finset
variable {A I X G : Type} [Fintype I] [DecidableEq I] [Fintype G]
  [AddCommGroup G] [DecidableEq G] [DecidableEq A]

def hashBit (bit : A → I → Bool) (h : I → G) (a : A) : G :=
  ∑ i, if bit a i then h i else 0

def collisions (bit : A → I → Bool) (G : Type) [Fintype G] [AddCommGroup G]
    [DecidableEq G] (a b : A) : Finset (I → G) :=
  univ.filter fun h => hashBit bit h a = hashBit bit h b

omit [DecidableEq A] in
theorem collisionBound (bit : A → I → Bool) (inj : Function.Injective bit)
    (a b : A) (ne : a ≠ b) :
    (collisions bit G a b).card * Fintype.card G ≤ Fintype.card (I → G) := by
  have ex : ∃ i, bit a i ≠ bit b i := by
    by_contra! h
    exact ne (inj (funext h))
  obtain ⟨i,hi⟩ := ex
  let enc : ↥(collisions bit G a b) × G → I → G :=
    fun p => Function.update p.1.val i p.2
  suffices Function.Injective enc by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective enc this
  rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ eq
  have xy : x = y := by simpa [enc] using congrFun eq i
  have off (j) (hj : j ≠ i) : u j = v j := by
    simpa [enc,hj] using congrFun eq j
  have part (c : A) :
      (∑ j ∈ univ.erase i, if bit c j then u j else 0) =
      ∑ j ∈ univ.erase i, if bit c j then v j else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [off j (mem_erase.mp hj).1]
  have h1 := (mem_filter.mp hu).2
  have h2 := (mem_filter.mp hv).2
  unfold hashBit at h1 h2
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => if bit b j then u j else 0)
    (mem_univ i), part a, part b] at h1
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => if bit b j then v j else 0)
    (mem_univ i)] at h2
  have uv : u = v := by
    funext j
    by_cases ji : j = i
    · subst j
      cases ha : bit a i <;> cases hb : bit b i <;> simp only [ha,hb, Bool.false_eq_true, if_false, if_true, add_zero, ne_eq, not_true_eq_false] at hi h1 h2
      · exact add_left_cancel (h1.symm.trans h2)
      · exact add_left_cancel (h1.trans h2.symm)
    exact off j ji
  subst v; subst y; rfl

def bad (bit : A → I → Bool) (G : Type) [Fintype G] [AddCommGroup G]
    [DecidableEq G] (S : Finset A) (a : A) :=
  (S.erase a).biUnion (collisions bit G a)

theorem half (bit : A → I → Bool) (inj : Function.Injective bit)
    (S : Finset A) (a : A) (hs : 2*S.card ≤ Fintype.card G) :
    2 * (bad bit G S a).card ≤ Fintype.card (I → G) := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
  rw [Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ card_biUnion_le))
  rw [sum_mul]
  have le := sum_le_sum (s := S.erase a) fun b hb =>
    collisionBound (G := G) bit inj a b (mem_erase.mp hb).1.symm
  rw [sum_const, smul_eq_mul] at le
  apply le_trans (Nat.mul_le_mul_left 2 le)
  rw [← Nat.mul_assoc, Nat.mul_comm _ (Fintype.card G)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 card_erase_le).trans hs)

def Isolates {r : ℕ} (bit : A → I → Bool) (S : X → Finset A) (H : Fin r → I → G) :=
  ∀ x a, a ∈ S x → ∃ j, ∀ b ∈ S x, hashBit bit (H j) a = hashBit bit (H j) b → a = b

omit [DecidableEq I] [DecidableEq G] [DecidableEq A] in
theorem capacity {r : ℕ} {bit : A → I → Bool} {S : X → Finset A} {H : Fin r → I → G}
    (h : Isolates bit S H) (x : X) : (S x).card ≤ r * Fintype.card G := by
  have ex (a : ↥(S x)) := h x a a.property
  choose j hj using ex
  let enc (a : ↥(S x)) := (j a, hashBit bit (H (j a)) a.val)
  have hi : Function.Injective enc := by
    intro a b e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    rw [← e1] at e2
    exact Subtype.ext (hj a b b.property e2)
  simpa using Fintype.card_le_of_injective enc hi

theorem simultaneous [Fintype X] [Fintype A] {r : ℕ}
    (bit : A → I → Bool) (inj : Function.Injective bit) (S : X → Finset A)
    (hs : ∀ x, 2*(S x).card ≤ Fintype.card G)
    (hr : Fintype.card (X × A) < 2^r) :
    ∃ H : Fin r → I → G, Isolates bit S H := by
  classical
  let M := Fintype.card (I → G)
  let loss (p : X × A) := Fintype.piFinset (fun _ : Fin r => bad bit G (S p.1) p.2)
  let lost := univ.biUnion loss
  have c : lost.card * 2^r < (M^r) * 2^r := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_biUnion_le (s := univ) (t := loss)))
    rw [sum_mul]
    have b (p : X × A) (_ : p ∈ (univ : Finset (X × A))) : (loss p).card * 2^r ≤ M^r := by
      rw [show (loss p).card = _ from Fintype.card_piFinset_const _ r, ← mul_pow, mul_comm]
      exact Nat.pow_le_pow_left (half bit inj _ _ (hs p.1)) r
    apply lt_of_le_of_lt (sum_le_sum b)
    rw [sum_const, smul_eq_mul, card_univ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hr (pow_pos (Fintype.card_pos) _)
  have sm : lost.card < (univ : Finset (Fin r → I → G)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_right c
  have e : ∃ H, H ∉ lost := by
    by_contra! he
    exact (Nat.not_le_of_gt sm) (card_le_card (fun a _ => he a))
  obtain ⟨H,no⟩ := e
  refine ⟨H, fun x a _ => ?_⟩
  by_contra! h
  apply no
  refine mem_biUnion.mpr ⟨(x,a), mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  obtain ⟨b,hb,e,ne⟩ := h j
  exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
end Sparse
