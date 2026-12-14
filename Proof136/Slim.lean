import Proof136.Cover

namespace Sparse.Horizon
open Finset
variable {n L : ℕ}

def lg (n L : ℕ) := (n+L).log2 + 1
def reps (n L : ℕ) := 11*(2*lg n L+10)
def spanBits (n L : ℕ) := L*reps n L
def trials (n L : ℕ) := n+spanBits n L+1
def rows (n L M : ℕ) := min (spanBits n L+2) (((15*M/16)^reps n L).log2+2)

theorem room (n L : ℕ) : 4*trials n L < 2^(2*lg n L+10) := by
  have h : n+L < 2^lg n L := Nat.lt_log2_self
  have hk : lg n L < 2^lg n L := Nat.lt_two_pow_self
  have b := Nat.mul_le_mul (show L ≤ 2^lg n L by omega)
    (show reps n L ≤ 132 * 2^lg n L by unfold reps; omega)
  rw [pow_add, mul_comm 2, pow_mul]
  unfold trials spanBits
  norm_num
  nlinarith

theorem margin (n L M : ℕ) (hm : 2 ≤ M) :
    trials n L * 2^rows n L M < M^reps n L := by
  let s := 15*M/16
  have hs : 1 ≤ s := by unfold s; omega
  have h : 2*s^11 ≤ M^11 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^11 by decide)
    calc
      _ = 2 * (16*s)^11 := by rw [mul_pow]; ac_rfl
      _ ≤ 2 * (15*M)^11 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by unfold s; omega) _)
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  have big := Nat.pow_le_pow_left h (2*lg n L+10)
  rw [mul_pow, ← pow_mul, ← pow_mul] at big
  have pos : 0 < s^reps n L := pow_pos hs _
  have w : 2^rows n L M ≤ 4*s^reps n L := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (min_le_right _ _))
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.log2_self_le pos.ne')
  calc
    _ ≤ trials n L * (4*s^reps n L) := Nat.mul_le_mul_left _ w
    _ = 4*trials n L * s^reps n L := by ac_rfl
    _ < _ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (room n L) pos) big

abbrev Tuple (n L : ℕ) := Fin (reps n L) → Word L
abbrev Key (n L M : ℕ) := Toe.Vec (spanBits n L + rows n L M)
abbrev Family (n L M : ℕ) := Fin (trials n L) → Key n L M

def toBit (b : Bool) : Toe.Bit := if b then 1 else 0
def vector (a : Tuple n L) : Toe.Vec (spanBits n L) := fun j =>
  let p : Fin L × Fin (reps n L) := finProdFinEquiv.symm j
  toBit (a p.2 p.1)
def imageAt {M : ℕ} (h : Key n L M) (a : Tuple n L) : Toe.Vec (rows n L M) :=
  Toe.linear h (vector a)
def powered (S : Addr n → Finset (Word L)) (x : Addr n) :=
  Fintype.piFinset (fun _ : Fin (reps n L) => S x)

def isolated (S : Addr n → Finset (Word L)) (M : ℕ) (H : Family n L M)
    (x : Addr n) (a : Tuple n L) (z : Fin (trials n L) → Tuple n L) : Prop :=
  (∀ i, a i ∈ S x) → ∃ j, (∀ i, z j i ∈ S x) →
    imageAt (H j) a = imageAt (H j) (z j) → a = z j

def Slim (S : Addr n → Finset (Word L)) (M : ℕ) : Prop :=
  if M ≤ 1 then M = 1 ∧ ∀ x c, c ∉ S x
  else ∃ H : Family n L M, ∀ x a z, isolated S M H x a z

theorem isoSpec (S : Addr n → Finset (Word L)) (M : ℕ) (H : Family n L M) :
    (∀ x a z, isolated S M H x a z) ↔ Toe.Isolates vector (powered S) H := by
  classical
  constructor
  · intro h x a ha
    by_contra! he
    choose z hz hc hd using he
    obtain ⟨j,hj⟩ := h x a z (Fintype.mem_piFinset.mp ha)
    exact hd j (hj (Fintype.mem_piFinset.mp (hz j)) (hc j))
  · intro h x a z ha
    obtain ⟨j,hj⟩ := h x a (Fintype.mem_piFinset.mpr ha)
    exact ⟨j,fun hz => hj (z j) (Fintype.mem_piFinset.mpr hz)⟩

theorem slimYes (S : Addr n → Finset (Word L)) (M : ℕ) (hm : 0 < M)
    (hs : ∀ x, 16*(S x).card ≤ 15*M) : Slim S M := by
  classical
  unfold Slim
  split
  · refine ⟨by omega,fun x c hc => ?_⟩
    have := hs x
    have := card_pos.mpr (show (S x).Nonempty from ⟨c,hc⟩)
    omega
  · have hi : Function.Injective (@vector n L) := by
      intro a b e
      funext i j
      have h : toBit (a i j) = toBit (b i j) := by
        simpa [vector] using congrFun e (finProdFinEquiv (j,i))
      cases ea : a i j <;> cases eb : b i j <;> simp_all [toBit]
    have size : Fintype.card (Addr n × Tuple n L) < 2^trials n L := by
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have place (x : Addr n) : 2*(powered S x).card ≤ 2^rows n L M := by
      rw [powered,Fintype.card_piFinset_const,rows]
      rcases le_total (spanBits n L+2) (((15*M/16)^reps n L).log2+2) with l|l
      · rw [min_eq_left l,pow_add,spanBits,pow_mul]
        have g : (S x).card ≤ 2^L := by simpa [Fintype.card_fun] using card_le_univ (S x)
        have := Nat.pow_le_pow_left g (reps n L)
        omega
      · rw [min_eq_right l,pow_succ]
        have := Nat.pow_le_pow_left (show (S x).card ≤ 15*M/16 by have := hs x; omega) (reps n L)
        have y : (15*M/16)^reps n L < 2^(((15*M/16)^reps n L).log2+1) := Nat.lt_log2_self
        omega
    obtain ⟨H,h⟩ := Toe.simultaneous vector hi (powered S) place size
    exact ⟨H,(isoSpec S M H).mpr h⟩

theorem slimSound (S : Addr n → Finset (Word L)) (M : ℕ)
    (ok : Slim S M) (x : Addr n) : (S x).card < M := by
  unfold Slim at ok
  split at ok
  · rw [ok.1,show S x = ∅ from eq_empty_iff_forall_not_mem.mpr (ok.2 x)]
    simp
  · obtain ⟨H,h⟩ := ok
    have c := Toe.capacity ((isoSpec _ _ _).mp h) x
    rw [powered,Fintype.card_piFinset_const] at c
    by_contra! hm
    exact Nat.not_le_of_gt (margin n L M (by omega)) ((Nat.pow_le_pow_left hm _).trans c)
end Sparse.Horizon
