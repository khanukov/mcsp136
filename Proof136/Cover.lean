import Proof136.Toeplitz
namespace Sparse.Toe
open Finset
variable {A X : Type} [DecidableEq A] {D k : ℕ}
def bad (bit : A → Vec D) (k : ℕ) (S : Finset A) (a : A) :=
  (S.erase a).biUnion ((fun b => clash k (bit a) (bit b)))

theorem half (bit : A → Vec D) (inj : Function.Injective bit)
    (S : Finset A) (a : A) (hs : 2*S.card ≤ 2^k) :
    2 * (bad bit k S a).card ≤ Fintype.card (Vec (D+k)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos k)
  rw [Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ card_biUnion_le))
  rw [sum_mul]
  have le := sum_le_sum (s := S.erase a) fun b hb =>
    (collision k (bit a) (bit b) (inj.ne (mem_erase.mp hb).1.symm)).le
  rw [sum_const, smul_eq_mul] at le
  apply le_trans (Nat.mul_le_mul_left 2 le)
  rw [← Nat.mul_assoc, Nat.mul_comm _ (2^k)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 card_erase_le).trans hs)

def Isolates {r : ℕ} (bit : A → Vec D) (S : X → Finset A) (H : Fin r → Vec (D+k)) :=
  ∀ x a, a ∈ S x → ∃ j, ∀ b ∈ S x, linear (H j) (bit a) = linear (H j) (bit b) → a = b

omit [DecidableEq A] in
theorem capacity {r : ℕ} {bit : A → Vec D} {S : X → Finset A} {H : Fin r → Vec (D+k)}
    (h : Isolates bit S H) (x : X) : (S x).card ≤ r * 2^k := by
  have ex (a : ↥(S x)) := h x a a.property
  choose j hj using ex
  let enc (a : ↥(S x)) := (j a, linear (H (j a)) (bit a.val))
  have hi : Function.Injective enc := by
    intro a b e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    rw [← e1] at e2
    exact Subtype.ext (hj a b b.property e2)
  simpa [Vec,Bit,Fintype.card_fun] using Fintype.card_le_of_injective enc hi

theorem simultaneous [Fintype X] [Fintype A] {r : ℕ}
    (bit : A → Vec D) (inj : Function.Injective bit) (S : X → Finset A)
    (hs : ∀ x, 2*(S x).card ≤ 2^k)
    (hr : Fintype.card (X × A) < 2^r) :
    ∃ H : Fin r → Vec (D+k), Isolates bit S H := by
  classical
  let M := Fintype.card (Vec (D+k))
  let loss (p : X × A) := Fintype.piFinset (fun _ : Fin r => bad bit k (S p.1) p.2)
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
  have sm : lost.card < (univ : Finset (Fin r → Vec (D+k))).card := by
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
end Sparse.Toe
