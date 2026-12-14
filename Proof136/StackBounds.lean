import Proof136.Reader
import Proof136.Terms

namespace Sparse.Stack
variable {k d : ℕ}
def Fits (k : ℕ) (c : Cell) := c.n < 2^(k+1) ∧ c.v.length ≤ k
def Safe (k : ℕ) (s : List Cell) := s.length ≤ k ∧ ∀ c ∈ s, Fits k c

theorem grow {c : Cell} (h : Fits k c) : Fits (k+1) c := by
  unfold Fits at *
  rw [pow_succ _ (k+1)]
  omega

theorem boolFits (b : Bool) (k : ℕ) : Fits k (.bit b) := by
  exact ⟨Nat.two_pow_pos _,Nat.zero_le _⟩

theorem numFits {m : ℕ} (h : m < 2^(k+1)) : Fits k (.num m) := ⟨h,Nat.zero_le _⟩

theorem vecFits {v : List Bool} (h : v.length ≤ k) : Fits k (.vec v) := ⟨Nat.two_pow_pos _,h⟩

theorem unaryFits {a : Cell} (ha : Fits k a) (o : U) : Fits (k+1) (uop a o) := by
  have p := Nat.two_pow_pos (k+1)
  have e := (BitVec.ofBoolListLE a.v).isLt.trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) ha.2)
  have h := ha.1
  rw [pow_succ] at h p
  cases o
  · apply boolFits
  · apply numFits
    rw [pow_succ,pow_succ]; split <;> omega
  · apply numFits
    rw [pow_succ,pow_succ]; omega
  · apply numFits
    rw [pow_succ,pow_succ]; omega

theorem binaryFits {a b : Cell} (ha : Fits k a) (hb : Fits k b) (o : B) :
    Fits (k+1) (bop a b o) := by
  have na := ha.1
  have nb := hb.1
  have vb := hb.2
  have m := Nat.mod_le a.n b.n
  have p := Nat.two_pow_pos (k+1)
  cases o <;> try apply boolFits
  · apply numFits
    rw [pow_succ]; omega
  · apply numFits
    rw [pow_succ]; omega
  · apply vecFits
    exact Nat.succ_le_succ vb

theorem gateFits {v : Cell} (hv : Fits k v) (a t l r : Cell) :
    Fits (k+1) (extend v a t l r) := by
  refine ⟨Nat.two_pow_pos _,?_⟩
  have := hv.2
  simp only [extend,cellVec]
  split <;> simp <;> omega

theorem pushSafe {v : Cell} {s : List Cell}
    (hv : Fits (k+1) v) (hs : Safe k s) : Safe (k+1) (v::s) := by
  refine ⟨Nat.succ_le_succ hs.1,?_⟩
  rw [List.forall_mem_cons]
  exact ⟨hv,fun c hc => grow (hs.2 c hc)⟩

theorem popSafe {a : Cell} {s : List Cell} (h : Safe k (a::s)) : Fits k a ∧ Safe k s := by
  obtain ⟨le,f⟩ := h
  rw [List.forall_mem_cons] at f
  exact ⟨f.1,Nat.le_trans (Nat.le_succ _) le,f.2⟩

theorem tickSafe (ρ : Word d) {s : List Cell} (hs : Safe k s) (op : ℕ) :
    Safe (k+1) (tick ρ s op) := by
  unfold tick
  generalize decode ρ op = o
  unfold perform
  split
  · exact pushSafe (boolFits _ _) hs
  · exact pushSafe (vecFits (Nat.zero_le _)) hs
  · exact pushSafe (numFits (Nat.two_pow_pos _)) hs
  · exact pushSafe (unaryFits (popSafe hs).1 _) (popSafe hs).2
  · exact pushSafe (binaryFits (popSafe (popSafe hs).2).1 (popSafe hs).1 _)
      (popSafe (popSafe hs).2).2
  · obtain ⟨hz,hs⟩ := popSafe hs
    obtain ⟨hy,hs⟩ := popSafe hs
    obtain ⟨_,hs⟩ := popSafe hs
    apply pushSafe _ hs
    split
    · exact grow hy
    · exact grow hz
  · obtain ⟨_,hs⟩ := popSafe hs
    obtain ⟨_,hs⟩ := popSafe hs
    obtain ⟨_,hs⟩ := popSafe hs
    obtain ⟨_,hs⟩ := popSafe hs
    obtain ⟨hv,hs⟩ := popSafe hs
    exact pushSafe (gateFits hv _ _ _ _) hs
  · simp [Safe]

theorem stackBound (ρ : Word d) (is : List ℕ) :
    Safe is.length (is.foldl (tick ρ) []) := by
  induction is using List.reverseRecOn with
  | nil => simp [Safe]
  | append_singleton xs x ih =>
    simpa only [List.length_append,List.length_singleton,List.foldl_append,List.foldl_cons,
      List.foldl_nil] using tickSafe ρ ih x

theorem safeLater {s : List Cell} (hs : Safe k s) : Safe (k+1) s :=
  ⟨hs.1.trans (Nat.le_succ k),fun c hc => grow (hs.2 c hc)⟩

def readerSafe (n : ℕ) : Reader → Prop
  | .start | .failed => True
  | .left a => a ≤ n
  | .right a b => a+b ≤ n
  | .count a b r => a+b+r ≤ n
  | .ops a b r i s => a+b+r+i ≤ n ∧ Safe n s

theorem transitionSafe (p y : Word d) (s : Reader) (x : Bool)
    (h : readerSafe k s) : readerSafe (k+1) (transition p y s x) := by
  cases s with
  | ops a b r i vs =>
    cases r with
    | zero => cases x <;> trivial
    | succ r =>
      cases x
      · exact ⟨by simp only [readerSafe] at h; omega, tickSafe _ h.2 _⟩
      · exact ⟨by simp only [readerSafe] at h; omega, safeLater h.2⟩
  | _ => cases x <;> simp [readerSafe,transition,Safe] at * <;> omega

/-- The machine runs on arbitrary raw bits. Counters, stack depth and
    payload widths are bounded after every prefix, including bad syntax. -/
theorem readerBound (p y : Word d) (w : List Bool) :
    readerSafe w.length (w.foldl (transition p y) .start) := by
  induction w using List.reverseRecOn with
  | nil => trivial
  | append_singleton xs x ih =>
    simpa only [List.length_append,List.length_singleton,List.foldl_append,List.foldl_cons,
      List.foldl_nil] using transitionSafe p y _ x ih

/-- A run starts with no input and can extend only by reading one bit.
    The third index is the number of word-machine transitions. -/
inductive Run (p y : Word d) : List Bool → Reader → ℕ → Prop
  | init : Run p y [] .start 0
  | next {w s i} (h : Run p y w s i) (b : Bool) : Run p y (w ++ [b]) (transition p y s b) (i+1)

theorem runExists (p y : Word d) (w : List Bool) :
    Run p y w (w.foldl (transition p y) .start) w.length := by
  induction w using List.reverseRecOn with
  | nil => exact .init
  | append_singleton xs x ih =>
    simpa only [List.length_append,List.length_singleton,List.foldl_append,List.foldl_cons,
      List.foldl_nil] using Run.next ih x

theorem runUnique {p y : Word d} {w s i} (h : Run p y w s i) :
    i = w.length ∧ s = w.foldl (transition p y) .start ∧ readerSafe i s := by
  induction h with
  | init => exact ⟨rfl,rfl,by trivial⟩
  | next _ b ih =>
    refine ⟨by simp [ih.1],by simp [ih.2],transitionSafe _ _ _ _ ih.2.2⟩

theorem quantifiedMachine (w : List Bool) :
    fixedLanguage w = true ↔ ∃ p : Word w.length, ∀ y : Word w.length,
      ∃ s, Run p y w s w.length ∧ readerSafe w.length s ∧ verdict s = true := by
  rw [fixedLanguage,decide_eq_true_eq]
  apply exists_congr
  intro p
  apply forall_congr'
  intro y
  constructor
  · exact fun h => ⟨_, runExists p y w,readerBound p y w,h⟩
  · rintro ⟨s,r,_,yes⟩
    rw [(runUnique r).2.1] at yes
    exact yes

end Sparse.Stack
