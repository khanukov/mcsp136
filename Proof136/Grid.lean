import Proof136.Binary
import Proof136.Circuit

namespace Sparse.Horizon
open Finset
variable {n L : ℕ}

def ones (n x : ℕ) := (univ : Finset (Fin n)).filter fun i => x.testBit i.val = true
def quota (n L : ℕ) := if n ≤ L then n else 2*(L / width n 0)
def Eligible (L : ℕ) (x : Addr n) := (ones n x.val).card ≤ quota n L
instance (L : ℕ) (x : Addr n) : Decidable (Eligible L x) := by unfold Eligible; infer_instance

def depthBits (n L : ℕ) := if n ≤ L then n else width n 0 * quota n L
theorem depthBound (n L : ℕ) : depthBits n L ≤ 2*L := by
  by_cases h : n ≤ L
  · simp [depthBits,h]; omega
  · simp only [depthBits,quota,if_neg h]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

-- Leading digit 0 denotes zero. A positive digit j places a one at j-1.
-- The lower digits are clipped below it, so redundant words preserve order.
def spread (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, z =>
    let d := 2^(a*r)
    let j := z / d
    if j = 0 then 0
    else 2^(j-1) + min (2^(j-1)-1) (spread a r (z % d))

theorem spreadZero (a r : ℕ) : spread a r 0 = 0 := by cases r <;> simp [spread]

theorem spreadMono (a r : ℕ) : Monotone (spread a r) := by
  induction r with
  | zero => intro x y _; exact le_rfl
  | succ r ih =>
    intro x y h
    let d := 2^(a*r)
    have le : x/d ≤ y/d := Nat.div_le_div_right h
    simp only [spread,← show d = 2^(a*r) from rfl]
    by_cases e : x/d = 0
    · rw [if_pos e]; omega
    have pos := Nat.pos_of_ne_zero e
    rw [if_neg e,if_neg (Nat.ne_of_gt (pos.trans_le le))]
    rcases le.eq_or_lt with eq|lt
    · have m1 := Nat.div_add_mod x d
      rw [eq] at m1
      have m2 := Nat.div_add_mod y d
      rw [eq]
      exact Nat.add_le_add_left (min_le_min le_rfl (ih (show x%d ≤ y%d by omega))) _
    · have z := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide)
        (show x/d-1+1 ≤ y/d-1 by omega)
      rw [pow_succ] at z
      omega

theorem sparseTail {x j : ℕ} (lt : j < n) (lo : 2^j ≤ x) (hi : x < 2^(j+1)) :
    (ones n (x-2^j)).card < (ones n x).card := by
  have eq : x = 2^j+(x-2^j) := (Nat.add_sub_of_le lo).symm
  rw [pow_succ] at hi
  have rem : x-2^j < 2^j := by omega
  apply card_lt_card
  constructor
  · intro i hi'
    simp only [ones,mem_filter,mem_univ,true_and] at hi' ⊢
    have lt' : i.val < j := by
      have e := Nat.testBit_implies_ge hi'
      by_contra! ge
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) ge).trans e)) rem
    rw [eq,Nat.testBit_two_pow_add_gt lt']
    exact hi'
  · intro sub
    have mem : (⟨j,lt⟩ : Fin n) ∈ ones n x := by
      simp only [ones,mem_filter,mem_univ,true_and]
      rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow rem]; rfl
    have := sub mem
    simp [ones,Nat.testBit_lt_two_pow rem] at this

theorem hits (n r x : ℕ) (lt : x < 2^n) (le : (ones n x).card ≤ r) :
    ∃ z < 2^(width n 0*r), spread (width n 0) r z = x := by
  induction r generalizing x with
  | zero =>
    by_cases h : x = 0
    · exact ⟨0,Nat.two_pow_pos _,h.symm⟩
    have l := Nat.log2_self_le h
    have a : x.log2 < n := by
      by_contra! ge
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) ge).trans l)) lt
    have := sparseTail a l Nat.lt_log2_self
    omega
  | succ r ih =>
    by_cases h : x = 0
    · exact ⟨0,Nat.two_pow_pos _,(spreadZero _ _).trans h.symm⟩
    let j := x.log2
    have lo : 2^j ≤ x := Nat.log2_self_le h
    have hi : x < 2^(j+1) := Nat.lt_log2_self
    have a : j < n := by
      by_contra! ge
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) ge).trans lo)) lt
    have tail := sparseTail a lo hi
    obtain ⟨z,b,e⟩ := ih (x-2^j) (by omega) (by omega)
    let d := 2^(width n 0*r)
    have digit : j+1 < 2^width n 0 := by
      have c : n+0+2 < 2^width n 0 := Nat.lt_log2_self
      omega
    refine ⟨d*(j+1)+z,?_,?_⟩
    · rw [Nat.mul_succ (width n 0) r,pow_add]
      have h1 : d*(j+1+1) ≤ d*2^width n 0 := Nat.mul_le_mul_left d digit
      rw [Nat.mul_succ d (j+1)] at h1
      change d*(j+1)+z < d*2^width n 0
      change z < d at b
      omega
    · have dp : 0 < d := Nat.two_pow_pos _
      have q : (d*(j+1)+z)/d = j+1 := by rw [Nat.mul_add_div dp,Nat.div_eq_of_lt b,Nat.add_zero]
      have m : (d*(j+1)+z)%d = z := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt b]
      rw [spread]
      simp only [← show d = 2^(width n 0*r) from rfl,q,m,Nat.succ_ne_zero,if_false,
        Nat.add_sub_cancel,e]
      rw [pow_succ] at hi
      omega

def extent (n L : ℕ) := 2^depthBits n L
def grid (n L i : ℕ) :=
  if i < extent n L then
    if n ≤ L then i else min (2^n) (spread (width n 0) (quota n L) i)
  else if i = extent n L then 2^n else 2^n+1

@[simp] theorem gridZero (n L : ℕ) : grid n L 0 = 0 := by
  simp [grid,extent,Nat.two_pow_pos,spreadZero]
@[simp] theorem gridEnd (n L : ℕ) : grid n L (extent n L) = 2^n := by simp [grid]
@[simp] theorem gridTop (n L : ℕ) : grid n L (extent n L+1) = 2^n+1 := by simp [grid]

theorem gridCap (n L i : ℕ) (le : i ≤ extent n L) : grid n L i ≤ 2^n := by
  have e : n ≤ L → extent n L = 2^n := fun h => by simp [extent,depthBits,h]
  unfold grid
  split
  · split
    · rename_i h
      exact le.trans_eq (e h)
    · exact min_le_left _ _
  · rw [if_pos (by omega)]

theorem gridBound (n L i : ℕ) : grid n L i ≤ 2^n+1 := by
  by_cases le : i ≤ extent n L
  · exact (gridCap _ _ _ le).trans (Nat.le_succ _)
  · rw [grid,if_neg (by omega),if_neg (by omega)]

theorem gridMono (n L : ℕ) : Monotone (grid n L) := by
  intro i j le
  by_cases hj : j < extent n L
  · rw [grid,grid,if_pos (le.trans_lt hj),if_pos hj]
    split
    · exact le
    · exact min_le_min le_rfl (spreadMono _ _ le)
  rcases (le_of_not_gt hj).eq_or_lt with h|h
  · rw [← h,gridEnd]; exact gridCap _ _ _ (le.trans_eq h.symm)
  · conv_rhs => rw [grid,if_neg hj,if_neg h.ne']
    exact gridBound _ _ _

theorem gridHit (x : Addr n) (e : Eligible L x) : ∃ i, grid n L i = x.val := by
  by_cases h : n ≤ L
  · exact ⟨x.val,by simp [grid,h,extent,depthBits,x.isLt]⟩
  obtain ⟨i,lt,v⟩ := hits _ _ _ x.isLt e
  have lt' : i < extent n L := by simpa only [extent,depthBits,if_neg h] using lt
  exact ⟨i,by rw [grid,if_pos lt',if_neg h,v,min_eq_right x.isLt.le]⟩

theorem adjacentCell {i : ℕ} (x : Addr n) (e : Eligible L x)
    (lo : grid n L i ≤ x.val) (hi : x.val < grid n L (i+1)) : grid n L i = x.val := by
  obtain ⟨j,hj⟩ := gridHit x e
  by_cases le : j ≤ i
  · exact lo.antisymm (hj ▸ gridMono n L le)
  · have := gridMono n L (show i+1 ≤ j by omega)
    omega

end Sparse.Horizon
