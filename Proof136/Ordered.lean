import Proof136.HorizonGame

/- An LF teacher returns an address only. No label or previous examples
   are supplied separately. The proposal type permits improper learners. -/
namespace Sparse.Ordered
open Horizon Finset
variable {n L : ℕ}

def diff (g f : Table n) := univ.filter fun x => g x ≠ f x
def first (g f : Table n) : Option (Addr n) :=
  if h : (diff g f).Nonempty then some ((diff g f).min' h) else none

theorem right (g f : Table n) (h : first g f = none) : ∀ x, g x = f x := by
  intro x
  by_contra e
  have hx : (diff g f).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  simp [first,hx] at h

theorem wrong (g f : Table n) {x : Addr n} :
    first g f = some x ↔ (∀ y : Addr n, y.val < x.val → g y = f y) ∧ g x ≠ f x := by
  unfold first
  constructor
  · intro h
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      refine ⟨fun y hy => ?_, (mem_filter.mp ((diff g f).min'_mem e)).2⟩
      by_contra t
      exact not_lt.mpr ((diff g f).min'_le y (mem_filter.mpr ⟨mem_univ _,t⟩)) hy
    · contradiction
  · rintro ⟨early,mis⟩
    have hx : x ∈ diff g f := mem_filter.mpr ⟨mem_univ _,mis⟩
    have ex : (diff g f).Nonempty := ⟨x,hx⟩
    rw [dif_pos ex]
    congr 1
    apply le_antisymm ((diff g f).min'_le _ hx)
    exact le_of_not_gt (fun lt => (mem_filter.mp ((diff g f).min'_mem ex)).2 (early _ lt))

inductive Tree (n L : ℕ) where
  | done (ans : Option (Word L))
  | ask (g : Table n) (next : Option (Addr n) → Tree n L)
  | batch (p : Plan (Task n L) (Option (Horizon.Active n L))) (next : Option (Horizon.Active n L) → Tree n L)

structure Result (L : ℕ) where
  out : Option (Word L)
  teacher : ℕ
  bits : ℕ

def run (O : Task n L → Bool) (f : Table n) : Tree n L → Result L
  | .done a => ⟨a,0,0⟩
  | .ask g k =>
    let r := run O f (k (first g f))
    ⟨r.out,r.teacher+1,r.bits⟩
  | .batch p k =>
    let z := play O p
    let r := run O f (k z.1)
    ⟨r.out,r.teacher,r.bits+z.2⟩

def Proper (D : Instance n L) (O : Task n L → Bool) (f : Table n) : Tree n L → Prop
  | .done _ => True
  | .ask g k => (∃ c, D.valid c = true ∧ D.eval c = g) ∧ Proper D O f (k (first g f))
  | .batch p k => Only O Shape p ∧ Proper D O f (k (play O p).1)

def loop (D : Instance n L) : ℕ → Option (Horizon.Active n L) → Tree n L
  | 0,_ | _+1,none => .done none
  | t+1,some a => .ask (D.eval a.code) fun
    | none => .done (some a.code)
    | some x => .batch (probe D (observe a x (!D.eval a.code x))) (loop D t)

def learner (D : Instance n L) : Tree n L :=
  .batch (Horizon.install (blank n L)) (loop D (2*L+1))

variable (D : Instance n L) (f : Table n)

theorem loopSpec (sep : Separated D) (t : ℕ) (m : Option (Horizon.Active n L)) (i : ℕ)
    (h : Horizon.Inv D f i m) (fuel : 2*L < t+rank m) :
    let r := run (judge D) f (loop D t m)
    Proper D (judge D) f (loop D t m) ∧ Correct D f r.out ∧
      r.teacher ≤ t ∧ r.bits ≤ t*changeCost n L := by
  induction t generalizing m i with
  | zero =>
    cases m with
    | none => exact ⟨trivial,h,le_rfl,Nat.zero_le _⟩
    | some a =>
      have b := Horizon.depth D f (a:=a) (i:=i) h
      simp only [rank] at fuel
      omega
  | succ t ih =>
    cases m with
    | none => exact ⟨trivial,h,Nat.zero_le _,Nat.zero_le _⟩
    | some a =>
      change Live D f i a at h
      have val := (Bool.and_eq_true _ _).mp h.member |>.1
      simp only [loop,Proper,run]
      cases e : first (D.eval a.code) f with
      | none =>
        exact ⟨⟨⟨a.code,val,rfl⟩,trivial⟩,⟨val,right _ _ e⟩,Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _⟩
      | some x =>
        obtain ⟨prior,err⟩ := (wrong _ _).mp e
        have hit : Live D f x.val a := { h with exactPast := prior }
        have bit : (!D.eval a.code x) = f x := by
          cases e1 : D.eval a.code x <;> cases e2 : f x <;> simp_all only [Bool.not_true,
            Bool.not_false,ne_eq,not_true_eq_false]
        obtain ⟨m,k,eq,inv,cost,step,ok⟩ := probeSpec D f sep x hit (fun q => err q.2)
        simp only [bit,Proper,run,eq]
        simp only [rank] at fuel
        obtain ⟨good,out,asks,bits⟩ := ih m _ inv (by omega)
        exact ⟨⟨⟨a.code,val,rfl⟩,ok,good⟩,out,Nat.succ_le_succ asks,
          by rw [Nat.succ_mul]; exact Nat.add_le_add bits cost⟩

theorem orderedSearch (sep : Separated D) :
    let r := run (judge D) f (learner D)
    Proper D (judge D) f (learner D) ∧ Correct D f r.out ∧
      r.teacher ≤ 2*L+1 ∧ r.bits ≤ total n L ∧ total n L ≤ 10*L^2+14*L+5 := by
  obtain ⟨m,k,eq,h,b,_,ok⟩ := installSpec D f _ (Horizon.initial D f)
  obtain ⟨a,c,t,u⟩ := loopSpec D f sep (2*L+1) m _ h (by omega)
  simp only [learner,Proper,run,eq]
  exact ⟨⟨ok,a⟩,c,t,by unfold total; omega,queryBound n L⟩

theorem allAddresses (h : n ≤ L) : Separated D := by
  intro c g x _ _
  simpa [Eligible,ones,quota,h] using
    (card_le_univ ((univ : Finset (Fin n)).filter fun i => x.val.testBit i.val = true))

theorem general (h : n ≤ L) :
    let r := run (judge D) f (learner D)
    Proper D (judge D) f (learner D) ∧ Correct D f r.out ∧
      r.teacher ≤ 2*L+1 ∧ r.bits ≤ 6*L^2+11*L+5 ∧
      ∀ q : Task n L, Shape q → (judge D q = true ↔
        ∃ p : Word (n+pWidth n L), ∀ y : Word (yWidth n L), checkBits D q p y = true) := by
  obtain ⟨p,c,t,b,_⟩ := orderedSearch D f (allAddresses D h)
  exact ⟨p,c,t,b.trans (shortDepth h),checkSpec D⟩

end Sparse.Ordered
