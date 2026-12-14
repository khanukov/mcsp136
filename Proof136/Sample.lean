import Proof136.Gap
namespace Sparse
open Finset
def q (n : ℕ) := 128*(n+1)
def K (n : ℕ) := 2*q n+1

theorem tailBound (n : ℕ) :
    2^(n+1)*63^K n < 8^K n * (9*63^q n) := by
  have c : 2*63^128 ≤ (64:ℕ)^128 := by decide
  have h := Nat.pow_le_pow_left c (n+1)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  change 2^(n+1)*63^q n ≤ 64^q n at h
  unfold K
  rw [pow_succ 63, pow_succ 8, pow_mul 63, pow_mul 8]
  calc
    _ = (2^(n+1)*63^q n) * (63^q n*63) := by rw [← pow_mul, mul_comm 2, pow_mul]; ring
    _ ≤ 64^q n * (63^q n*63) := Nat.mul_le_mul_right _ h
    _ < _ := by norm_num; nlinarith [show 0 < 64^q n * 63^q n by positivity]

variable {U : Type} [Fintype U]
def weight (p : U → Prop) [DecidablePred p] (u : U) : ℕ := if p u then 9 else 7

theorem price (p : U → Prop) [DecidablePred p]
    (h : 16*(univ.filter p).card ≤ 7*Fintype.card U) :
    8*(∑ u, weight p u) ≤ 63*Fintype.card U := by
  have e (u : U) : weight p u = 7+2*(if p u then 1 else 0) := by
    unfold weight; split <;> decide
  simp only [e,sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, card_univ,smul_eq_mul]
  change 8 * (Fintype.card U * 7 + 2 * (univ.filter p).card) ≤ _
  omega

theorem costly {n : ℕ} (p : Fin (K n) → Prop) [DecidablePred p]
    (h : q n < (univ.filter p).card) :
    9*63^q n ≤ ∏ j, weight p j := by
  unfold weight
  rw [prod_ite,prod_const,prod_const]
  have eq := filter_card_add_filter_neg_card_eq_card p (s := univ)
  rw [card_univ,Fintype.card_fin] at eq
  unfold K at eq
  let d := (univ.filter p).card - (q n+1)
  let e := (univ.filter fun j => ¬ p j).card
  have e1 : (univ.filter p).card = q n+1+d := by unfold d; omega
  change (univ.filter p).card + e = 2*q n + 1 at eq
  have e2 : d + e = q n := by omega
  rw [e1,pow_add,pow_succ]
  calc
    _ = (9^q n * 9) * (7^d * 7^e) := by
      rw [← pow_add,e2,show (63:ℕ)=9*7 by decide,mul_pow]; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem sample {n : ℕ} [Nonempty U] (p : (Addr n × Bool) → U → Prop)
    [∀ i, DecidablePred (p i)] :
    ∃ s : Fin (K n) → U, ∀ i,
      16*(univ.filter (p i)).card ≤ 7*Fintype.card U →
      (univ.filter fun j => p i (s j)).card ≤ q n := by
  classical
  let I := (univ : Finset (Addr n × Bool)).filter fun i =>
    16*(univ.filter (p i)).card ≤ 7*Fintype.card U
  let W (i : Addr n × Bool) (s : Fin (K n) → U) := ∏ j, weight (p i) (s j)
  let m := Fintype.card U
  have cost (i) (hi : i ∈ I) : 8^K n * (∑ s, W i s) ≤ (63*m)^K n := by
    have e := Fintype.prod_sum (κ := fun _ : Fin (K n) => U) (fun _ u => weight (p i) u)
    rw [prod_const, card_univ, Fintype.card_fin] at e
    unfold W
    rw [← e,← mul_pow]
    exact Nat.pow_le_pow_left (price _ (mem_filter.mp hi).2) _
  have ic : I.card ≤ 2^(n+1) := by
    simpa [Fintype.card_prod,pow_succ] using card_le_univ I
  have tot : 8^K n * (∑ s, ∑ i ∈ I, W i s) <
      8^K n * (∑ _ : Fin (K n) → U, 9*63^q n) := by
    rw [sum_comm,mul_sum]
    apply lt_of_le_of_lt (sum_le_sum cost)
    rw [sum_const,smul_eq_mul,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ic)
    rw [mul_pow,← mul_assoc, mul_comm (Fintype.card U ^ K n), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (tailBound n) (pow_pos Fintype.card_pos _)
  by_contra! he
  apply Nat.not_le_of_gt tot
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro s _
  obtain ⟨i,hi,large⟩ := he s
  apply le_trans _ (single_le_sum (f := fun i => W i s) (fun _ _ => Nat.zero_le _)
    (show i ∈ I from mem_filter.mpr ⟨mem_univ _,hi⟩))
  exact costly (fun j => p i (s j)) large

variable {n L : ℕ}
abbrev Eval (n L : ℕ) := Word L → Addr n → Bool
abbrev Panel (n L : ℕ) := Fin (K n) → Word L

def vote (E : Eval n L) (s : Panel n L) (x : Addr n) : Bool :=
  decide (q n < (univ.filter fun j => E (s j) x = true).card)

def opp (E : Eval n L) (V : Finset (Word L)) (s : Panel n L) (x : Addr n) :=
  V.filter fun c => E c x ≠ vote E s x

theorem samplePanel (E : Eval n L) (V : Finset (Word L)) (hv : V.Nonempty) :
    ∃ s : Panel n L, (∀ j, s j ∈ V) ∧ ∀ x, 16*(opp E V s x).card ≤ 9*V.card := by
  classical
  letI : Nonempty ↥V := ⟨⟨hv.choose,hv.choose_spec⟩⟩
  let p (i : Addr n × Bool) (c : ↥V) := E c.val i.1 = i.2
  obtain ⟨s,h⟩ := sample p
  let l : Panel n L := fun j => (s j).val
  refine ⟨l, fun j => (s j).property, fun x => ?_⟩
  let b := vote E l x
  have maj : q n < (univ.filter fun j => p (x,b) (s j)).card := by
    have e := filter_card_add_filter_neg_card_eq_card
      (fun j => E (l j) x = true) (s := univ)
    rw [card_univ,Fintype.card_fin] at e
    unfold K at e
    simp only [Bool.not_eq_true] at e
    change q n < (univ.filter fun j => E (l j) x = b).card
    unfold b vote
    by_cases t : q n < (univ.filter fun j => E (l j) x = true).card
    · simpa only [decide_eq_true t] using t
    rw [decide_eq_false t]
    change (univ.filter fun j => E (l j) x = true).card + (univ.filter fun j => E (l j) x = false).card = 2*q n+1 at e
    omega
  have cnt : (univ.filter (p (x,b))).card = (V.filter fun c => E c x = b).card := by
    apply card_bij (fun u _ => u.val)
    · intro a ha; exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro _ _ _ _ h'; exact Subtype.ext h'
    · intro a ha
      exact ⟨⟨a,(mem_filter.mp ha).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩,rfl⟩
  have gt := mt (h (x,b)) (Nat.not_le_of_gt maj)
  rw [cnt,Fintype.card_coe] at gt
  have e := filter_card_add_filter_neg_card_eq_card (fun c => E c x = b) (s := V)
  change 16*(V.filter fun c => ¬ E c x = b).card ≤ _
  omega
end Sparse
