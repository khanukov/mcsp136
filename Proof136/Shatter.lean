import Proof136.Multiplexer
/- MCSP-138, Median/Shatter.lean, adapted to the MCSP-136 encoding and
   a wider size regime. Here every gate is compiled through Network. -/
namespace Sparse.Network
variable {n s a b : ℕ}

def Full (D : Instance n s) (H : ℕ) :=
  H < 2^n ∧ ∀ t : Table n, ∃ c, D.valid c = true ∧
    ∀ x : Addr n, x.val < H → D.eval c x = t x
def lo (h : a+b < n) (i : Fin a) : Fin n := ⟨i.val,by omega⟩
def hi (h : a+b < n) (j : Fin b) : Fin n := ⟨a+j.val,by omega⟩

def split (h : a+b < n) (i : Fin (2^(a+b))) : Word b × Word a :=
  (fun j => i.val.testBit (hi h j).val, fun j => i.val.testBit (lo h j).val)

theorem splitInj (h : a+b < n) : Function.Injective (split h) := by
  intro x y e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases d : i < a+b
  · by_cases l : i < a
    · exact congrFun (congrArg Prod.snd e) ⟨i,l⟩
    have u : x.val.testBit (a+(i-a)) = y.val.testBit (a+(i-a)) :=
      congrFun (congrArg Prod.fst e) ⟨i-a,by omega⟩
    rwa [Nat.add_sub_of_le (by omega : a ≤ i)] at u
  have z (p : Fin (2^(a+b))) : p.val.testBit i = false := by
    have r := Nat.testBit_mod_two_pow p.val (a+b) i
    simpa [Nat.mod_eq_of_lt p.isLt,d] using r
  rw [z,z]


theorem shatter (h : a+b < n) (cost : 2^(2^a)*(5*2^a) + 4*2^b ≤ s) :
    Full (circuits n s) (2^(a+b)) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h
  refine ⟨lt,fun t => ?_⟩
  let f : Word b → Column a := fun y z => t (Fin.castLE lt.le (Function.invFun (split h) (y,z)))
  obtain ⟨x,v,g⟩ := columns (lo h) (hi h) f cost
  refine ⟨x,v,fun i le => (g i).trans ?_⟩
  have r := Function.leftInverse_invFun (splitInj h) ⟨i.val,le⟩
  exact congrArg (fun z => t (Fin.castLE lt.le z)) r

theorem tenLinear (k : ℕ) (d : 8 ≤ k) : 10*k ≤ 2^k := by
  induction k, d using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem params (r : ℕ) (large : 16 ≤ r) (room : 2*r ≤ n) :
    ∃ a b : ℕ, a+b < n ∧ 2^(2^a)*(5*2^a)+4*2^b ≤ 2^r ∧ 2^r*r ≤ 32*2^(a+b) := by
  let a := (r/2).log2
  let b := r-3
  have u : 2^a ≤ r/2 := Nat.log2_self_le (by omega)
  have d : r/2 < 2^(a+1) := Nat.lt_log2_self
  have d8 : 8 ≤ 2^a := by
    by_contra! q
    have l : a < 3 := by
      by_contra! g
      exact not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) g) q
    have e : 2^(a+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ar : a < 2^a := Nat.lt_two_pow_self
  have sum : a+b < n := by unfold b; omega
  have e : 2^r = 2^b*8 := by
    rw [show r = b+3 by unfold b; omega,pow_add]
    rfl
  refine ⟨a,b,sum,?_,?_⟩
  · have g : 2^(2^a)*2^(2^a) ≤ 2^r := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have small : 2*(2^(2^a)*(5*2^a)) ≤ 2^r := by
      apply le_trans _ g
      simpa only [mul_left_comm (2:ℕ) (2^(2^a)),← mul_assoc (2:ℕ) 5] using
        (show 2*(2^(2^a)*(5*2^a)) ≤ 2^(2^a)*2^(2^a) by
          rw [mul_left_comm,← mul_assoc 2 5]; exact Nat.mul_le_mul_left _ (tenLinear _ d8))
    omega
  · rw [pow_succ] at d
    rw [e,pow_add]
    have g := Nat.mul_le_mul_left (2^b) (show r ≤ 4*2^a by omega)
    nlinarith only [g]


/-- The hard family includes polynomial budgets as well as 2^ceil(sqrt n). -/
def Regime (n s : ℕ) := 16 ≤ s.log2 ∧ 2*s.log2 ≤ n ∧ n ≤ s

theorem scale (h : Regime n s) : codeLen n s ≤ 4*(s*s.log2) := by
  obtain ⟨large,_,le⟩ := h
  have lower := Nat.log2_le_self s
  have u : s < 2^(s.log2+1) := Nat.lt_log2_self
  have cap : width n s ≤ s.log2+3 := by
    have p : n+s+2 < 2^(s.log2+3) := by
      rw [show s.log2+3 = s.log2+1+2 by omega,pow_add]
      omega
    have z := Nat.log2_self_le (by omega : n+s+2 ≠ 0)
    unfold width
    by_contra! bad
    exact not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show s.log2+3 ≤ (n+s+2).log2 by omega)) (z.trans_lt p)
  unfold codeLen slots
  apply le_trans (Nat.mul_le_mul_left _ cap)
  nlinarith

theorem fullPrefix (h : Regime n s) :
    ∃ H, Full (circuits n s) H ∧ codeLen n s ≤ 256*H := by
  obtain ⟨a,b,d,c,l⟩ := params _ h.1 h.2.1
  have cap := Nat.log2_self_le (show s ≠ 0 by have := h.1; intro hs; simp [hs] at this)
  have hi : s < 2^(s.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at hi
  have step := Nat.mul_le_mul_right s.log2 hi.le
  exact ⟨_,shatter d (c.trans cap),by nlinarith only [step,scale h,l]⟩
end Sparse.Network
