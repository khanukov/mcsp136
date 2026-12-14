import Mathlib.Data.Fintype.BigOperators

/- A signed literal (v,b) holds exactly when v has value b.
   Guarded assignments compile to two clauses, including for constant writes. -/
namespace Sparse.Tableau
variable {X Y : Type} {m n : Nat}

abbrev Clause (X : Type) := List (X × Bool)
abbrev CNF (X : Type) := List (Clause X)
def holds (a : X → Bool) (c : Clause X) : Prop := ∃ p ∈ c, a p.1 = p.2
def sat (a : X → Bool) (f : CNF X) : Prop := ∀ c ∈ f, holds a c

structure Source (X : Type) where
  wire : X
  fn : Bool → Bool

def read (s : Source X) (a : X → Bool) : Bool := s.fn (a s.wire)

def write (g : List X) (d : X) (s : Source X) : CNF X :=
  [false,true].map fun b =>
    (s.wire,!b) :: (d,s.fn b) :: g.map (fun v => (v,false))

theorem writeSpec (a : X → Bool) (g : List X) (d : X) (s : Source X) :
    sat a (write g d s) ↔ ((∀ i ∈ g, a i = true) → a d = read s a) := by
  constructor
  · intro h hg
    obtain ⟨p,hp,he⟩ := h _ (List.mem_map.mpr
      ⟨a s.wire,by cases a s.wire <;> simp,rfl⟩)
    simp only [List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨v,hv,rfl⟩
    · simp at he
    · exact he
    · simp [hg v hv] at he
  · intro h c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    by_cases hg : ∀ i ∈ g, a i = true
    · by_cases hb : a s.wire = b
      · exact ⟨(d,s.fn b),by simp,by simpa [read,hb] using h hg⟩
      · refine ⟨(s.wire,!b), by simp, ?_⟩
        change a s.wire = (!b)
        cases b <;> simp_all
    · push_neg at hg
      obtain ⟨v,hv,e⟩ := hg
      exact ⟨(v,false),by simp [hv],by simpa using e⟩

structure Enum (X : Type) (m : Nat) where
  xs : List X
  all : ∀ x, x ∈ xs
  len : xs.length = m

def fins (n : Nat) : Enum (Fin n) n :=
  ⟨List.finRange n,List.mem_finRange,by simp⟩

def join (u : Enum X m) (v : Enum Y n) : Enum (X ⊕ Y) (m+n) :=
  ⟨u.xs.map .inl ++ v.xs.map .inr,by intro x; cases x <;> simp [u.all,v.all],
   by simp [u.len,v.len]⟩

theorem flatLength (l : List X) (f : X → List Y) (h : ∀ x, (f x).length = n) :
    (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,
                               Nat.succ_mul,Nat.add_comm n]

def cross (u : Enum X m) (v : Enum Y n) : Enum (X × Y) (m*n) :=
  ⟨u.xs.flatMap (fun i => v.xs.map (fun j => (i,j))),by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,u.all i,List.mem_map.mpr ⟨j,v.all j,rfl⟩⟩,
    by rw [flatLength _ _ (n:=n) (by simp [v.len]),u.len]⟩

def block (e : Enum X m) (f : X → CNF Y) := e.xs.flatMap f

theorem blockSpec (a : Y → Bool) (e : Enum X m) (f : X → CNF Y) :
    sat a (block e f) ↔ ∀ i, sat a (f i) := by
  constructor
  · exact fun h i c hc => h c (List.mem_flatMap.mpr ⟨i,e.all i,hc⟩)
  · intro h c hc
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
    exact h i c hi

theorem satAppend (a : X → Bool) (f g : CNF X) :
    sat a (f ++ g) ↔ sat a f ∧ sat a g := by
  simp [sat,or_imp,forall_and]

def bounded (f : CNF X) (k : Nat) : Prop :=
  f.length = k ∧ ∀ c ∈ f, c.length ≤ 5

theorem writeBound (g : List X) (d : X) (s : Source X) (hg : g.length ≤ 3) :
    bounded (write g d s) 2 := by
  refine ⟨rfl,?_⟩
  intro c hc
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  simp [hg]

theorem blockBound (e : Enum X m) (f : X → CNF Y) (h : ∀ i, bounded (f i) n) :
    bounded (block e f) (m*n) := by
  refine ⟨(flatLength e.xs f (fun i => (h i).1)).trans (by rw [e.len]),?_⟩
  intro c hc
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
  exact (h i).2 c hi

theorem appendBound {f g : CNF X} (hf : bounded f m) (hg : bounded g n) :
    bounded (f ++ g) (m+n) := by
  refine ⟨by rw [List.length_append,hf.1,hg.1],?_⟩
  intro c hc
  exact (List.mem_append.mp hc).elim (hf.2 c) (hg.2 c)
end Sparse.Tableau
