import Proof136.Binary
/- The triangular construction and fiber count adapt MCSP-138 Median/Hash.lean
   (976f1e9, Dmitry Khanukov, MIT) to rectangular matrices without offsets. -/
namespace Sparse.Toe
open Finset
abbrev Bit := ZMod 2
abbrev Vec (n : Nat) := Fin n → Bit
variable {L k : Nat}

def diag (i : Fin (k)) (j : Fin L) : Fin (L+k) :=
  ⟨i.val + (L-1-j.val), by omega⟩

def linear (d : Vec (L+k)) (z : Vec L) : Vec (k) :=
  fun i => ∑ j, d (diag i j) * z j

theorem subVec (d : Vec (L+k)) (x y : Vec L) :
    linear d (x-y) = linear d x - linear d y := by
  ext i
  simp [linear,mul_sub,sum_sub_distrib]

theorem addDiag (a b : Vec (L+k)) (x : Vec L) :
    linear (a+b) x = linear a x + linear b x := by
  ext i
  simp [linear,add_mul,sum_add_distrib]

theorem triangular (z : Vec L) (nz : z ≠ 0) (v : Vec (k)) :
    ∃ d, linear d z = v := by
  have ex : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  classical
  let s := univ.filter fun j => z j ≠ 0
  have sn : s.Nonempty := by simpa [s,Finset.Nonempty] using ex
  let j := s.min' sn
  have hj : z j ≠ 0 := (mem_filter.mp (s.min'_mem sn)).2
  have jlt := j.isLt
  have small (b : Fin L) (hb : b < j) : z b = 0 := by
    by_contra h
    exact (not_le.mpr hb) (s.min'_le b (by simp [s,h]))
  suffices aux : ∀ n ≤ k, ∃ d, ∀ i : Fin (k), i.val < n → linear d z i = v i by
    obtain ⟨d,h⟩ := aux (k) le_rfl
    exact ⟨d,funext fun i => h i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun _ h => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨d,hd⟩ := ih (by omega)
    let i : Fin (k) := ⟨n,by omega⟩
    let delta := (v i - linear d z i)
    let e : Vec (L+k) := fun t => if t = diag i j then delta else 0
    refine ⟨d+e,fun a ha => ?_⟩
    rw [addDiag,Pi.add_apply]
    by_cases h : a = i
    · subst a
      have he : linear e z i = delta * z j := by
        unfold linear
        rw [sum_eq_single j]
        · simp [e]
        · intro b _ hb
          have hne : diag i b ≠ diag i j := by
            intro eqd; have ee := congrArg Fin.val eqd; change i.val + (L-1-b.val) = i.val + (L-1-j.val) at ee
            omega
          simp [e,hne]
        · simp
      rw [he,(show ∀ t : Bit, t ≠ 0 → t = 1 by decide) _ hj,mul_one]
      unfold delta
      exact add_sub_cancel _ _
    · have lt : a.val < n := by have ne : a.val ≠ n := fun he => h (Fin.ext he); omega
      have he : linear e z a = 0 := by
        apply sum_eq_zero
        intro b _
        by_cases hb : b < j
        · simp [small b hb]
        have hne : diag a b ≠ diag i j := by
          intro eqd; have ee := congrArg Fin.val eqd; change a.val + (L-1-b.val) = n + (L-1-j.val) at ee
          omega
        simp [e,hne]
      rw [he,add_zero,hd a lt]

theorem fibers {S T : Type} [AddCommGroup S] [AddCommGroup T] [Fintype S]
    [Fintype T] [DecidableEq T] (f : S → T) (plus : ∀ a b, f (a+b) = f a + f b)
    (onto : Function.Surjective f) :
    Fintype.card T * (univ.filter fun a => f a = 0).card = Fintype.card S := by
  have eq (y : T) : (univ.filter fun a => f a = y).card =
      (univ.filter fun a => f a = 0).card := by
    obtain ⟨d,rfl⟩ := onto y
    apply card_bij (fun a _ => a-d)
    · intro a ha
      have e := (mem_filter.mp ha).2
      have t := plus (a-d) d
      rw [sub_add_cancel,e] at t
      simp [show f (a-d) = 0 from add_right_cancel (t.symm.trans (zero_add _).symm)]
    · intro a _ b _ h
      exact sub_left_inj.mp h
    · intro b hb
      exact ⟨b+d,by simp [plus,(mem_filter.mp hb).2],add_sub_cancel_right _ _⟩
  have res := sum_card_fiberwise_eq_card_filter (univ : Finset S) univ f
  simpa [eq] using res


def clash (k : ℕ) (x y : Vec L) :=
  univ.filter fun d : Vec (L+k) => linear (k:=k) d x = linear d y

theorem collision (k : ℕ) (x y : Vec L) (ne : x ≠ y) :
    (clash k x y).card * 2^k = Fintype.card (Vec (L+k)) := by
  have t := fibers (fun d : Vec (L+k) => linear (k:=k) d (x-y))
    (fun a b => addDiag _ _ _) (triangular _ (sub_ne_zero.mpr ne))
  rw [mul_comm]
  simpa only [clash,Vec,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card,subVec,sub_eq_zero] using t
end Sparse.Toe
