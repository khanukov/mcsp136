import Proof136.TeacherLower

/- In the LF model a longest matching legal prefix suffices to simulate
   one arbitrary proposal. The construction is information-theoretic. -/
namespace Sparse.Ordered
open Finset
variable {n L : ℕ} (D : Instance n L)

def common (g f : Table n) : ℕ :=
  match first g f with
  | none => 2^n
  | some x => x.val

def longest (g h : Table n) :=
  ∀ f, Real D f → common g f ≤ common g h

theorem projection (g : Table n) (ok : ∃ f, Real D f) :
    ∃ c, D.valid c = true ∧ longest D g (D.eval c) := by
  let S := univ.filter (fun c => D.valid c = true)
  obtain ⟨f,c,h,_⟩ := ok
  obtain ⟨a,ha,m⟩ := S.exists_max_image (fun w => common g (D.eval w))
    ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨a,(mem_filter.mp ha).2,?_⟩
  rintro f ⟨w,v,e⟩
  rw [← show D.eval w = f from funext e]
  exact m w (mem_filter.mpr ⟨mem_univ _,v⟩)

/-- The outer none means rejection. The inner none is LF equality. -/
def decode : Option (Addr n) → Option (Addr n) → Option (Option (Addr n))
  | none, j => some j
  | i, none => some i
  | some x, some y =>
    if x.val < y.val then some (some x)
    else if y.val < x.val then some (some y) else none

theorem decodeSpec (g h f : Table n) (m : longest D g h) :
    match decode (first g h) (first h f) with
    | some i => i = first g f
    | none => ¬ Real D f := by
  cases a : first g h with
  | none =>
    have e := funext (right _ _ a)
    simp [decode,e]
  | some x =>
    obtain ⟨p,d⟩ := (wrong _ _).mp a
    cases b : first h f with
    | none =>
      have e := funext (right _ _ b)
      subst f
      simp [decode,a]
    | some y =>
      obtain ⟨q,u⟩ := (wrong _ _).mp b
      simp only [decode]
      by_cases l : x.val < y.val
      · rw [if_pos l]
        exact ((wrong g f).mpr ⟨fun z hz => (p z hz).trans (q z (hz.trans l)),
          fun he => d (he.trans (q x l).symm)⟩).symm
      · rw [if_neg l]
        by_cases t : y.val < x.val
        · rw [if_pos t]
          exact ((wrong _ _).mpr ⟨fun z hz => (p z (hz.trans t)).trans (q z hz),
            fun he => u ((p y t).symm.trans he)⟩).symm
        · rw [if_neg t]
          have e : y = x := Fin.ext (by omega)
          subst y
          have bit : g x = f x := by
            cases eg : g x <;> cases eh : h x <;> cases ef : f x <;> simp_all
          intro r
          have z := m f r
          unfold common at z
          rw [a] at z
          cases v : first g f with
          | none => rw [v] at z; exact (not_le.mpr x.isLt) z
          | some i =>
            rw [v] at z
            change i.val ≤ x.val at z
            have bad := ((wrong _ _).mp v).2
            rcases z.eq_or_lt with e|lt
            · exact bad ((Fin.ext e : i = x).symm ▸ bit)
            · exact bad ((p _ lt).trans (q _ lt))

/-- Fix the target-independent oracle, precomputing its branches. The new
    tree keeps the transcript cost on realizable tables. On every table
    it either simulates the old tree or detects nonrealizability early. -/
theorem properize (O : Horizon.Task n L → Bool) (p : Tree n L) :
    ∃ q : Tree n L, ∀ f, Proper D O f q ∧
      (run O f q).teacher ≤ (run O f p).teacher ∧
      (((run O f q).teacher = (run O f p).teacher ∧ (run O f q).out = (run O f p).out) ∨
       (¬ Real D f ∧ (run O f q).out = none)) := by
  by_cases ok : ∃ f, Real D f
  · induction p with
    | done a => exact ⟨.done a,fun _ => ⟨trivial,le_rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
    | batch a k ih => exact ih (play O a).1
    | ask g k ih =>
      obtain ⟨c,v,best⟩ := projection D g ok
      choose r spec using ih
      let next (i : Option (Addr n)) : Tree n L :=
        match decode (first g (D.eval c)) i with
        | none => .done none
        | some j => r j
      refine ⟨.ask (D.eval c) next, fun f => ?_⟩
      have s := decodeSpec D g _ f best
      refine ⟨⟨⟨c,v,rfl⟩,?_⟩,?_⟩
      · simp only [next]
        split
        · trivial
        · exact (spec _ f).1
      · simp only [run,next]
        cases e : decode (first g (D.eval c)) (first (D.eval c) f) with
        | none =>
          rw [e] at s
          exact ⟨Nat.succ_le_succ (Nat.zero_le _),Or.inr ⟨s,rfl⟩⟩
        | some j =>
          rw [e] at s
          change j = first g f at s
          subst j
          obtain ⟨_,le,a⟩ := spec (first g f) f
          exact ⟨Nat.succ_le_succ le, a.imp (fun e => ⟨congrArg Nat.succ e.1,e.2⟩) id⟩
  · exact ⟨.done none,fun f => ⟨trivial,Nat.zero_le _,
      Or.inr ⟨fun h => ok ⟨f,h⟩,rfl⟩⟩⟩

theorem noTeacherGap (O : Horizon.Task n L → Bool) (p : Tree n L)
    (correct : ∀ f, Correct D f (run O f p).out) :
    ∃ q : Tree n L, ∀ f, Proper D O f q ∧ Correct D f (run O f q).out ∧
      (run O f q).teacher ≤ (run O f p).teacher ∧
      (Real D f → (run O f q).teacher = (run O f p).teacher ∧
        (run O f q).out = (run O f p).out) := by
  obtain ⟨q,h⟩ := properize D O p
  refine ⟨q,fun f => ?_⟩
  obtain ⟨legal,le,s⟩ := h f
  refine ⟨legal,?_,le,fun r => s.resolve_right (fun z => z.1 r)⟩
  rcases s with a|a
  · rw [a.2]; exact correct _
  · rw [a.2]; exact a.1

end Sparse.Ordered
