import Proof136.Isolation
namespace Sparse
open Finset
abbrev Word (L : ℕ) := Fin L → Bool
abbrev Addr (n : ℕ) := Fin (2^n)

def copies (n L : ℕ) := 16*(2*(n+L)+10)
def rounds (n L : ℕ) := n + L*copies n L + 1
def bins (n L M : ℕ) := 2*(15*M/16)^copies n L + 1

theorem slack (n L : ℕ) : 3*rounds n L < 2^(2*(n+L)+10) := by
  have h : n+L+1 ≤ 2^(n+L) := Nat.lt_two_pow_self
  have h2 := Nat.pow_le_pow_left h 2
  rw [pow_add _ _ 10, mul_comm 2 (n+L),pow_mul]
  unfold rounds copies
  norm_num
  nlinarith

theorem powerMargin (n L M : ℕ) (hm : 2 ≤ M) :
    rounds n L * bins n L M < M^copies n L := by
  let s := 15*M/16
  have hs : 1 ≤ s := by unfold s; omega
  have h : 2*s^16 ≤ M^16 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^16 by decide)
    calc
      _ = 2 * (16*s)^16 := by rw [mul_pow]; ac_rfl
      _ ≤ 2 * (15*M)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold s; omega) _)
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  have big := Nat.pow_le_pow_left h (2*(n+L)+10)
  rw [mul_pow, ← pow_mul, ← pow_mul] at big
  have pos : 0 < s^copies n L := pow_pos hs _
  calc
    _ ≤ rounds n L * (3*s^copies n L) := Nat.mul_le_mul_left _ (by unfold bins; unfold s at *; omega)
    _ = 3*rounds n L * s^copies n L := by ac_rfl
    _ < _ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (slack n L) pos) big

variable {n L : ℕ}
abbrev Block (n L : ℕ) := Fin (copies n L) → Word L
abbrev Coord (n L : ℕ) := Fin (copies n L) × Fin L
abbrev Seeds (n L M : ℕ) := Fin (rounds n L) → Coord n L → ZMod (bins n L M)
instance (n L M : ℕ) : NeZero (bins n L M) := ⟨Nat.succ_ne_zero _⟩

def flat (a : Block n L) (i : Coord n L) := a i.1 i.2
def powerSetAt (S : Addr n → Finset (Word L)) (x : Addr n) :=
  Fintype.piFinset (fun _ : Fin (copies n L) => S x)

-- A universal challenge supplies one competing block per seed.
def clear (S : Addr n → Finset (Word L)) (M : ℕ) (H : Seeds n L M)
    (x : Addr n) (a : Block n L) (z : Fin (rounds n L) → Block n L) : Prop :=
  (∀ i, a i ∈ S x) → ∃ j, (∀ i, z j i ∈ S x) →
    hashBit flat (H j) a = hashBit flat (H j) (z j) → a = z j

def Small (S : Addr n → Finset (Word L)) (M : ℕ) : Prop :=
  if M ≤ 1 then M = 1 ∧ ∀ x c, c ∉ S x
  else ∃ H : Seeds n L M, ∀ x a z, clear S M H x a z

theorem clear_iff (S : Addr n → Finset (Word L)) (M : ℕ) (H : Seeds n L M) :
    (∀ x a z, clear S M H x a z) ↔ Isolates flat (powerSetAt S) H := by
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

theorem small_accept (S : Addr n → Finset (Word L)) (M : ℕ) (hm : 0 < M)
    (hs : ∀ x, 16*(S x).card ≤ 15*M) : Small S M := by
  classical
  unfold Small
  split
  · refine ⟨by omega,fun x c hc => ?_⟩
    have := hs x
    have := card_pos.mpr (show (S x).Nonempty from ⟨c,hc⟩)
    omega
  · have hi : Function.Injective (@flat n L) := by
      intro a b e
      exact funext fun i => funext fun j => congrFun e (i,j)
    have size : Fintype.card (Addr n × Block n L) < 2^rounds n L := by
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hs' (x : Addr n) :
        2*(powerSetAt S x).card ≤ Fintype.card (ZMod (bins n L M)) := by
      rw [ZMod.card, powerSetAt, Fintype.card_piFinset_const]
      exact Nat.le_succ_of_le (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left (by have := hs x; omega) _))
    obtain ⟨H,h⟩ := simultaneous flat hi (powerSetAt S) hs' size
    exact ⟨H,(clear_iff S M H).mpr h⟩

theorem small_sound (S : Addr n → Finset (Word L)) (M : ℕ)
    (ok : Small S M) (x : Addr n) : (S x).card < M := by
  unfold Small at ok
  split at ok
  · rw [ok.1,show S x = ∅ from eq_empty_iff_forall_not_mem.mpr (ok.2 x)]
    simp
  · obtain ⟨H,h⟩ := ok
    have c := capacity ((clear_iff _ _ _).mp h) x
    rw [powerSetAt,Fintype.card_piFinset_const,ZMod.card] at c
    by_contra! hm
    exact Nat.not_le_of_gt (powerMargin n L M (by omega)) ((Nat.pow_le_pow_left hm _).trans c)
end Sparse
