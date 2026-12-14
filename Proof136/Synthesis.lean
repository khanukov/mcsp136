import Core136
import Proof136.Sample
import Proof136.Protocol

namespace Sparse
open Finset
variable {n L : ℕ}
structure Instance (n L : ℕ) where
  valid : Word L → Bool
  eval : Eval n L

structure Event (n L : ℕ) where
  x : Addr n
  label : Bool
  old : Panel n L
abbrev Log (n L : ℕ) := List (Event n L)
structure Memory (n L : ℕ) where
  log : Log n L
  current : Panel n L

def readLog (E : Eval n L) (x : Addr n) : Log n L → Panel n L → Bool
  | [], p => vote E p x
  | e::es, p => if x < e.x then readLog E x es e.old
    else if x = e.x then e.label else vote E p x

abbrev Idx (n L : ℕ) := Fin (K n) × Fin L
def unpack (w : Idx n L → Bool) : Panel n L := fun i j => w (i,j)

inductive Request (n L : ℕ)
  | live (l : Log n L)
  | count (l : Log n L) (M : ℕ)
  | synth (l : Log n L) (M : ℕ) (r : List (Idx n L)) (v : Idx n L → Bool)
  | finalCode (s : Memory n L) (r : List (Fin L)) (v : Word L)

variable (D : Instance n L)
def fits (l : Log n L) (c : Word L) : Bool :=
  D.valid c && l.all (fun e => D.eval c e.x == e.label)

-- Specification only. The client never materializes this set.
def space (l : Log n L) := univ.filter fun c => fits D l c = true
@[simp] theorem membership (l : Log n L) (c : Word L) :
    c ∈ space D l ↔ fits D l c = true := by simp [space]

def Good (l : Log n L) (M : ℕ) (w : Idx n L → Bool) :=
  (∀ j, fits D l (unpack w j) = true) ∧ Small (opp D.eval (space D l) (unpack w)) M

def MatchCode (s : Memory n L) (c : Word L) :=
  D.valid c = true ∧ ∀ x, D.eval c x = readLog D.eval x s.log s.current

def Yes : Request n L → Prop
  | .live l => ∃ c, fits D l c = true
  | .count l M => M > 2^L ∨ Small (fun _ : Addr n => space D l) M
  | .synth l M r v => ∃ w, Extends r v w ∧ Good D l M w
  | .finalCode s r v => ∃ c, Extends r v c ∧ MatchCode D s c

-- Total logical semantics of a bit reply. No algorithmic choice in the client.
noncomputable def oracle (u : Request n L) : Bool := by
  classical
  exact decide (Yes D u)

@[simp] theorem yes (u : Request n L) : oracle D u = true ↔ Yes D u := by
  classical
  simp [oracle]

theorem estimatePlan (l : Log n L) (hv : (space D l).Nonempty) :
    ∃ u, (space D l).card ≤ u ∧ 15*u < 16*(space D l).card ∧
      play (oracle D) (cut (.count l) L 1 (2^L+1)) = (u,L) := by
  have bound : (space D l).card ≤ 2^L := by
    simpa [Fintype.card_fun] using card_le_univ (space D l)
  have large (c) (le : c ≤ (space D l).card) : oracle D (.count l c) = false := by
    rw [Bool.eq_false_iff,ne_eq,yes,Yes]
    rintro (h|h)
    · omega
    · exact Nat.not_lt_of_le le (small_sound _ _ h ⟨0,by positivity⟩)
  have small (c) (hc : 0 < c) (h : 16*(space D l).card ≤ 15*c) :
      oracle D (.count l c) = true := by
    rw [yes,Yes]
    exact .inr (small_accept _ _ hc (fun _ => h))
  exact cutSpec _ _ _ large small _ _ _ (by decide) (large 1 (card_pos.mpr hv))
    ((yes _ _).mpr (.inl (by omega))) (by have := Nat.two_pow_pos L; omega) (by omega)

def cost (n L : ℕ) := 1 + L + K n*L
def threshold (u : ℕ) := (3*u+4)/5

theorem witnessPanel (l : Log n L) (hv : (space D l).Nonempty)
    (u : ℕ) (lo : (space D l).card ≤ u) (hi : 15*u < 16*(space D l).card) :
    ∃ w, Good D l (threshold u) w := by
  obtain ⟨p,hp,d⟩ := samplePanel D.eval _ hv
  refine ⟨fun j => p j.1 j.2,fun j => (membership D l _).mp (hp j),?_⟩
  have := card_pos.mpr hv
  exact small_accept _ _ (by unfold threshold; omega)
    (fun x => (MCSP.margins _ _ _ lo hi).1 (d x))

def Ready (l : Log n L) (p : Panel n L) : Prop :=
  (space D l).Nonempty ∧ ∀ x, 25*(opp D.eval (space D l) p x).card < 16*(space D l).card

def rebuild (l : Log n L) : Plan (Request n L) (Option (Panel n L)) :=
  .ask (.live l) fun b => if b then
    (cut (.count l) L 1 (2^L+1)).thenDo fun u =>
      (extract (.synth l (threshold u))).thenDo fun w => .done (some (unpack w))
  else .done none

theorem rebuildSpec (l : Log n L) :
    ((space D l) = ∅ ∧ play (oracle D) (rebuild l) = (none,1)) ∨
    ∃ p, Ready D l p ∧ play (oracle D) (rebuild l) = (some p,cost n L) := by
  have eq : oracle D (.live l) = true ↔ (space D l).Nonempty := by
    simp [Yes,Finset.Nonempty]
  by_cases h : (space D l).Nonempty
  · right
    obtain ⟨u,lo,hi,rep⟩ := estimatePlan D l h
    obtain ⟨w,hw,got⟩ := extractSpec (oracle D) (.synth l (threshold u))
      (Good D l (threshold u)) (fun _ _ => yes _ _) (witnessPanel D l h u lo hi)
    refine ⟨unpack w,⟨h,fun x => (MCSP.margins _ _ _ lo hi).2
      (small_sound _ _ hw.2 x)⟩,?_⟩
    unfold rebuild
    rw [play,eq.mpr h, if_pos rfl]
    have r := chain (oracle D) _ (fun u =>
      (extract (.synth l (threshold u))).thenDo fun v => .done (some (unpack v))) rep
      (chain _ _ _ got (show play (oracle D) (.done (some (unpack w))) = (_,0) from rfl))
    rw [r]
    simp [cost,Fintype.card_prod]; omega
  · left
    have e := Bool.eq_false_iff.mpr (mt eq.mp h)
    exact ⟨not_nonempty_iff_eq_empty.mp h,by simp [rebuild,play,e]⟩
end Sparse
