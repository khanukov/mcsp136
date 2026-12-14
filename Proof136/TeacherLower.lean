import Proof136.Ordered
import Proof136.Shatter

namespace Sparse.Ordered
open Network
variable {n L H i : ℕ}

def Agrees (i : ℕ) (u v : Table n) := ∀ x : Addr n, x.val < i → u x = v x

theorem freeze (g t : Table n) (hi : i < 2^n) :
    ∃ u : Table n, Agrees i u t ∧ ∀ f, Agrees (i+1) f u → first g f = first g u := by
  let x : Addr n := ⟨i,hi⟩
  let u := Function.update t x (!g x)
  have e : g x ≠ u x := by simp [u]
  refine ⟨u,fun y hy => Function.update_of_ne (show y ≠ x by
    intro eq; subst y; exact (Nat.lt_irrefl i) hy) _ _,fun f h => ?_⟩
  cases a : first g u with
  | none => exact (e (right _ _ a x)).elim
  | some z =>
    obtain ⟨before,bad⟩ := (wrong _ _).mp a
    have le : z.val ≤ i := le_of_not_gt fun lt => e (before x lt)
    exact (wrong _ _).mpr ⟨fun y l => (before y l).trans (h y (by omega)).symm,
      fun he => bad (he.trans (h z (by omega)))⟩

theorem leafPrefix (O : Horizon.Task n L → Bool) (p : Tree n L)
    (t : Table n) (le : i ≤ H) (size : H < 2^n) :
    ∃ u j a, i ≤ j ∧ j ≤ H ∧ Agrees i u t ∧
      ∀ f, Agrees j f u → (j = H ∨ (run O f p).out = a) ∧ j ≤ i+(run O f p).teacher := by
  induction p generalizing i t with
  | done a => exact ⟨t,i,a,le_rfl,le,fun _ _ => rfl,fun _ _ => ⟨Or.inr rfl,le_rfl⟩⟩
  | batch r k ih =>
    obtain ⟨u,j,a,lo,hi,early,all⟩ := ih (play O r).1 t le
    exact ⟨u,j,a,lo,hi,early,fun f h => by simpa only [run] using all f h⟩
  | ask g k ih =>
    by_cases l : i < H
    · obtain ⟨v,old,same⟩ := freeze g t (l.trans size)
      obtain ⟨u,j,a,lo,hi,early,all⟩ := ih (first g v) v (Nat.succ_le_of_lt l)
      refine ⟨u,j,a,by omega,hi,fun x hx => (early x (by omega)).trans (old x hx),fun f h => ?_⟩
      have eq := same f (fun x hx => (h x (by omega)).trans (early x hx))
      obtain ⟨z,c⟩ := all f h
      simp only [run,eq]
      exact ⟨z,by omega⟩
    · exact ⟨t,i,none,le_rfl,le,fun _ _ => rfl,fun _ _ =>
        ⟨Or.inl (by omega),Nat.le_add_right _ _⟩⟩

def Real (D : Instance n L) (f : Table n) := ∃ c, Solves D f c

theorem extend {D : Instance n L} (h : Full D H) (t : Table n) :
    ∃ f, Real D f ∧ Agrees H f t := by
  obtain ⟨c,v,e⟩ := h.2 t
  exact ⟨D.eval c,⟨c,v,fun _ => rfl⟩,e⟩

theorem uniqueOutput {D : Instance n L} {f g : Table n} (r : Real D f)
    {a : Option (Word L)} (h : Correct D f a) (u : Correct D g a) : f = g := by
  cases a with
  | none => exact False.elim (h r)
  | some w => exact funext fun x => (h.2 x).symm.trans (u.2 x)

/-- Only the LF answers depend on the unknown target. Even arbitrary proposals
    and unbounded, fixed advice in O are permitted here. -/
theorem teacherLower {D : Instance n L} (full : Full D H)
    (O : Horizon.Task n L → Bool) (p : Tree n L)
    (exactOn : ∀ f, Real D f → Correct D f (run O f p).out) :
    ∃ f, Real D f ∧ H ≤ (run O f p).teacher := by
  obtain ⟨t,j,a,_,le,_,all⟩ := leafPrefix O p (fun _ => false) (Nat.zero_le H) full.1
  obtain ⟨f,rf,hf⟩ := extend full t
  obtain ⟨same,cost⟩ := all f (fun x hx => hf x (hx.trans_le le))
  by_cases e : j = H
  · exact ⟨f,rf,by omega⟩
  have lt : j < H := by omega
  let y : Addr n := ⟨j,lt.trans full.1⟩
  obtain ⟨g,rg,hg⟩ := extend full (Function.update t y (!f y))
  have u : Agrees j g t := by
    intro x hx
    have ne : x ≠ y := by intro q; subst x; exact (Nat.lt_irrefl j) hx
    exact (hg x (hx.trans lt)).trans (Function.update_of_ne ne _ _)
  have cf := exactOn f rf
  have cg := exactOn g rg
  rw [same.resolve_left e] at cf
  rw [(all g u).1.resolve_left e] at cg
  have eq := congrFun (uniqueOutput rf cf cg) y
  have bit : g y = !f y := by simpa using hg y lt
  simp [← eq] at bit

theorem circuitLower {s : ℕ} (h : Regime n s)
    (O : Horizon.Task n (codeLen n s) → Bool) (p : Tree n (codeLen n s))
    (exactOn : ∀ f, Real (circuits n s) f → Correct (circuits n s) f (run O f p).out) :
    ∃ f, Real (circuits n s) f ∧ codeLen n s ≤ 256*(run O f p).teacher := by
  obtain ⟨H,full,b⟩ := fullPrefix h
  obtain ⟨f,r,c⟩ := teacherLower full O p exactOn
  exact ⟨f,r,b.trans (Nat.mul_le_mul_left _ c)⟩
end Sparse.Ordered
