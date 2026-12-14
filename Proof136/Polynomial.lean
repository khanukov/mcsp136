import Proof136.ShortOracle
import Proof136.Local

namespace Sparse.Stack

def Poly (f : ℕ → ℕ → ℕ) := ∃ k : ℕ, ∀ n s, f n s ≤ (n+s+2)^k

theorem constantPoly (c : ℕ) : Poly (fun _ _ => c) := by
  exact ⟨c,fun n s => Nat.le_trans (Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_left (by omega) c)⟩

theorem nPoly : Poly (fun n _ => n) :=
  ⟨1,fun _ _ => by dsimp only; rw [pow_one]; omega⟩
theorem sPoly : Poly (fun _ s => s) :=
  ⟨1,fun _ _ => by dsimp only; rw [pow_one]; omega⟩
theorem widthPoly : Poly width := by
  refine ⟨2,fun n s => ?_⟩
  have := Nat.log2_le_self (n+s+2)
  unfold width
  nlinarith

variable {f g : ℕ → ℕ → ℕ}

theorem plusPoly (x : Poly f) (y : Poly g) : Poly (fun n s => f n s + g n s) := by
  obtain ⟨a,h⟩ := x
  obtain ⟨b,k⟩ := y
  refine ⟨a+b+1,fun n s => ?_⟩
  have hp : 0 < n+s+2 := by omega
  have u := (h n s).trans (Nat.pow_le_pow_right hp (Nat.le_add_right a b))
  have v := (k n s).trans (Nat.pow_le_pow_right hp (Nat.le_add_left b a))
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem timesPoly (x : Poly f) (y : Poly g) : Poly (fun n s => f n s * g n s) := by
  obtain ⟨a,h⟩ := x
  obtain ⟨b,k⟩ := y
  exact ⟨a+b,fun n s => by rw [pow_add]; exact Nat.mul_le_mul (h n s) (k n s)⟩

theorem codePoly : Poly codeLen := by
  exact timesPoly (plusPoly (timesPoly (constantPoly 3) sPoly) (constantPoly 2)) widthPoly

local infixl:65 " ⊞ " => plusPoly
local infixl:70 " ⊠ " => timesPoly
local notation "C" => constantPoly

theorem qPoly : Poly (fun n _ => q n) := C 128 ⊠ (nPoly ⊞ C 1)
theorem KPoly : Poly (fun n _ => K n) := C 2 ⊠ qPoly ⊞ C 1

theorem callPoly : Poly (fun n s =>
    let L := codeLen n s
    (2*L+1)*(1+L+K n*L)+1+L) :=
  (C 2 ⊠ codePoly ⊞ C 1) ⊠ (C 1 ⊞ codePoly ⊞ KPoly ⊠ codePoly) ⊞ C 1 ⊞ codePoly

theorem memoryPoly : Poly (fun n s => memoryBits n (codeLen n s)) := by
  simp only [memoryBits,histWidth_eq]
  exact C 1 ⊞ ((C 1 ⊞ (nPoly ⊞ (C 1 ⊞ KPoly ⊠ codePoly))) ⊠
    (C 2 ⊠ codePoly) ⊞ KPoly ⊠ codePoly)

theorem copiesPoly : Poly (fun n s => copies n (codeLen n s)) :=
  C 16 ⊠ (C 2 ⊠ (nPoly ⊞ codePoly) ⊞ C 10)
theorem roundsPoly : Poly (fun n s => rounds n (codeLen n s)) :=
  nPoly ⊞ codePoly ⊠ copiesPoly ⊞ C 1
theorem digitsPoly : Poly (fun n s => digits n (codeLen n s)) :=
  (codePoly ⊞ C 1) ⊠ copiesPoly ⊞ C 2
theorem argPoly : Poly (fun n s => firstBits n (codeLen n s) + secondBits n (codeLen n s)) :=
  codePoly ⊞ (KPoly ⊠ codePoly ⊞ digitsPoly ⊠ (copiesPoly ⊠ codePoly) ⊠ roundsPoly) ⊞
  (nPoly ⊞ (codePoly ⊞ (codePoly ⊠ copiesPoly ⊞ codePoly ⊠ copiesPoly ⊠ roundsPoly)))

theorem netPoly : Poly netCost :=
  (C 3 ⊠ sPoly ⊞ C 2 ⊞ sPoly ⊞ C 4) ⊠ (C 100 ⊠ (nPoly ⊞ sPoly ⊞ widthPoly ⊞ C 1))
theorem fitPoly : Poly fitCost :=
  netPoly ⊞ (C 1 ⊞ (C 2 ⊠ codePoly ⊞ C 1) ⊠ (netPoly ⊞ C 3)) ⊞ C 1
theorem votePoly : Poly voteCost :=
  (qPoly ⊞ C 1) ⊞ (C 1 ⊞ KPoly ⊠ (netPoly ⊞ C 2)) ⊞ C 1
theorem dissentPoly : Poly dissentCost :=
  fitPoly ⊞ netPoly ⊞ votePoly ⊞ C 3
theorem pastPoly : Poly (fun n s => pastCost n s (2*codeLen n s)) :=
  votePoly ⊞ C 2 ⊠ codePoly ⊠ (votePoly ⊞ C 8 ⊠ nPoly ⊞ C 13)
theorem totalPoly : Poly (fun n s => totalCost n (codeLen n s)) :=
  C 1 ⊞ copiesPoly ⊠ codePoly ⊠ (C 2 ⊠ digitsPoly ⊞ C 6)
theorem comparePoly : Poly (fun n s => compareCost n (codeLen n s)) :=
  C 2 ⊠ (totalPoly ⊞ (C 2 ⊠ (digitsPoly ⊞ C 1) ⊞ C 2) ⊞ C 1) ⊞ C 1
theorem equalPoly : Poly (fun n s => equalCost n (codeLen n s)) :=
  C 1 ⊞ copiesPoly ⊠ codePoly ⊠ C 4
theorem gamePoly (h : Poly f) :
    Poly (fun n s => gameCost n (codeLen n s) (f n s)) := by
  have t := C 1 ⊞ copiesPoly ⊠ (h ⊞ C 1)
  exact h ⊞ C 3 ⊞ (t ⊞ (C 1 ⊞ roundsPoly ⊠ (t ⊞ (comparePoly ⊞ equalPoly ⊞ C 2) ⊞ C 2 ⊞ C 1)) ⊞ C 2)

theorem budgetPoly : Poly budget :=
  fitPoly ⊞ (gamePoly fitPoly ⊞ C 2) ⊞
  ((C 1 ⊞ KPoly ⊠ codePoly ⊠ C 4) ⊞ (C 1 ⊞ KPoly ⊠ (fitPoly ⊞ C 1)) ⊞
    gamePoly dissentPoly ⊞ C 2) ⊞
  ((C 1 ⊞ codePoly ⊠ C 4) ⊞ netPoly ⊞ netPoly ⊞ pastPoly ⊞ C 3)
theorem lengthPoly : Poly maxBits :=
  C 1 ⊞ (argPoly ⊞ C 2 ⊞ (budgetPoly ⊞ C 1 ⊞ budgetPoly ⊠ (C 19 ⊞ argPoly)))

end Sparse.Stack
