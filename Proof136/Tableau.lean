import Proof136.Machine
import Proof136.CNF

/- Bounded computations of a uniform machine as width-five CNFs.
   There are no extra uniqueness clauses. A true guard writes the entire
   next row, assigning even its false bits. -/
namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1
variable (M : UniformTM) (n B : Nat)

abbrev Pos := Fin (tapeLength n B)
abbrev Tag := Fin M.stateCount ⊕ Pos n B ⊕ (Pos n B × Option Bool)
abbrev Slot := Fin (B+1) × Tag M n B
abbrev Atom := Fin n ⊕ Slot M n B
abbrev Trigger := Fin M.stateCount × Pos n B × Option Bool

def symbols : Enum (Option Bool) 3 :=
  ⟨[none,some false,some true],by rintro (_|(_|_)) <;> simp,rfl⟩

def width := M.stateCount + (tapeLength n B + tapeLength n B * 3)
def casesPerStep := M.stateCount * (tapeLength n B * 3)
def tags : Enum (Tag M n B) (width M n B) :=
  join (fins M.stateCount) (join (fins _) (cross (fins _) symbols))
def triggers : Enum (Trigger M n B) (casesPerStep M n B) :=
  cross (fins _) (cross (fins _) symbols)

def bit (c : Config M.stateCount n B) : Tag M n B → Bool
  | .inl q => decide (c.state = q)
  | .inr (.inl i) => decide (c.head = i)
  | .inr (.inr (j,b)) => decide (c.tape j = b)

def flag (t : Fin (B+1)) (r : Tag M n B) : Atom M n B := .inr (t,r)

def startSource (r : Tag M n B) : Source (Atom M n B) :=
  let const := fun b => (⟨flag M n B 0 r, fun _ => b⟩ : Source (Atom M n B))
  match r with
  | .inl q => const (decide (M.start = q))
  | .inr (.inl i) => const (decide (i.val = 0))
  | .inr (.inr (i,b)) =>
    if h : i.val < n then ⟨.inl ⟨i.val,h⟩, fun x => decide (some x = b)⟩
    else const (decide (none = b))

def guardBits (t : Fin (B+1)) (k : Trigger M n B) :=
  [flag M n B t (.inl k.1),flag M n B t (.inr (.inl k.2.1)),
   flag M n B t (.inr (.inr k.2))]

def nextSource (t : Fin (B+1)) (k : Trigger M n B) (r : Tag M n B) :
    Source (Atom M n B) :=
  let op := M.step k.1 k.2.2
  let src := flag M n B t r
  match r with
  | .inl q => ⟨src, fun _ => decide (op.1 = q)⟩
  | .inr (.inl i) => ⟨src, fun _ => decide (moveHead k.2.1 op.2.2 = i)⟩
  | .inr (.inr (j,b)) =>
    if j = k.2.1 then ⟨src, fun _ => decide (op.2.1 = b)⟩ else ⟨src,id⟩

def initial := block (tags M n B) fun r =>
  write [] (flag M n B 0 r) (startSource M n B r)
def transition (t : Fin B) := block (triggers M n B) fun k =>
  block (tags M n B) fun r =>
    write (guardBits M n B t.castSucc k) (flag M n B t.succ r)
      (nextSource M n B t.castSucc k r)
def legalRun := initial M n B ++ block (fins B) (transition M n B)
def verdict (b : Bool) : CNF (Atom M n B) :=
  [[(flag M n B (Fin.last B) (.inl M.accept),b)]]
def compile (b : Bool) := legalRun M n B ++ verdict M n B b

def clauses := width M n B * 2 + B * (casesPerStep M n B * (width M n B * 2)) + 1

theorem compileBound (b : Bool) : bounded (compile M n B b) (clauses M n B) := by
  apply appendBound
  · apply appendBound
    · exact blockBound _ _ (fun _ => writeBound _ _ _ (by simp))
    · apply blockBound
      intro t
      apply blockBound
      intro k
      apply blockBound
      intro r
      exact writeBound _ _ _ (by simp [guardBits])
  · simp [verdict,bounded]

theorem atomCount : Fintype.card (Atom M n B) = n + (B+1)*width M n B := by
  simp [width,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

variable (x : Bitstring n) (z : Slot M n B → Bool)

def agrees (t : Fin (B+1)) (c : Config M.stateCount n B) :=
  ∀ r, z (t,r) = bit M n B c r

theorem initialRead (r : Tag M n B) :
    read (startSource M n B r) (Sum.elim x z) = bit M n B (initialConfig M B x) r := by
  rcases r with q | i | ⟨i,b⟩
  · rfl
  · simp [read,startSource,bit,initialConfig,Fin.ext_iff,eq_comm]
  · by_cases h : i.val < n <;> simp [read,startSource,bit,initialConfig,h]

theorem initialSpec :
    sat (Sum.elim x z) (initial M n B) ↔ agrees M n B z 0 (initialConfig M B x) := by
  simp only [initial,blockSpec,writeSpec,initialRead,agrees,flag,Sum.elim_inr]
  simp

variable (t : Fin B) (c : Config M.stateCount n B)

def triggerOf : Trigger M n B := (c.state,c.head,c.tape c.head)

theorem guardSpec (h : agrees M n B z t.castSucc c) (k : Trigger M n B) :
    (∀ i ∈ guardBits M n B t.castSucc k, Sum.elim x z i = true) ↔
      k = triggerOf M n B c := by
  rcases k with ⟨q,i,b⟩
  unfold agrees at h
  simp [guardBits,flag,h,bit,triggerOf]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

theorem nextRead (h : agrees M n B z t.castSucc c) (r : Tag M n B) :
    read (nextSource M n B t.castSucc (triggerOf M n B c) r) (Sum.elim x z) =
      bit M n B (M.stepConfig c) r := by
  unfold agrees at h
  rcases r with q | i | ⟨j,b⟩
  · rfl
  · rfl
  · by_cases e : j = c.head <;>
      simp [read,nextSource,triggerOf,e,flag,h,bit,UniformTM.stepConfig]

theorem transitionSpec (h : agrees M n B z t.castSucc c) :
    sat (Sum.elim x z) (transition M n B t) ↔ agrees M n B z t.succ (M.stepConfig c) := by
  simp only [transition,blockSpec,writeSpec,guardSpec M n B x z t c h]
  constructor
  · intro a r
    exact (a _ r rfl).trans (nextRead M n B x z t c h r)
  · rintro a k r rfl
    exact (a r).trans
      (nextRead M n B x z t c h r).symm

def actual (s : Slot M n B) :=
  bit M n B (M.run s.1.val (initialConfig M B x)) s.2

theorem legalSpec :
    sat (Sum.elim x z) (legalRun M n B) ↔ z = actual M n B x := by
  rw [legalRun,satAppend,initialSpec,blockSpec]
  constructor
  · rintro ⟨ha,hs⟩
    have rows (i : Fin (B+1)) :
        agrees M n B z i (M.run i.val (initialConfig M B x)) := by
      induction i using Fin.induction with
      | zero => exact ha
      | succ j ih => exact (transitionSpec M n B x z j _ ih).mp (hs j)
    funext ⟨i,r⟩
    exact rows i r
  · rintro rfl
    refine ⟨fun _ => rfl,?_⟩
    intro j
    have e : agrees M n B (actual M n B x) j.castSucc
        (M.run j.val (initialConfig M B x)) := fun _ => rfl
    exact (transitionSpec M n B x _ j _ e).mpr (fun _ => rfl)

theorem compileSpec (b : Bool) :
    sat (Sum.elim x z) (compile M n B b) ↔
      z = actual M n B x ∧ (AcceptsWithin M B x ↔ b = true) := by
  rw [compile,satAppend,legalSpec]
  apply and_congr_right
  rintro rfl
  simp only [sat,verdict,holds,List.mem_singleton,forall_eq,exists_eq_left,flag,
    Sum.elim_inr,actual,bit,Fin.val_last,← acceptsAt_budget_iff_acceptsWithin,AcceptsAt]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]

theorem acceptsCNF : (∃ z, sat (Sum.elim x z) (compile M n B true)) ↔
    AcceptsWithin M B x := by
  simp [compileSpec]

theorem nonacceptsCNF : (∃ z, sat (Sum.elim x z) (compile M n B false)) ↔
    ¬ AcceptsWithin M B x := by
  simp [compileSpec]

/-- Universal traces are checked against the negation of the bad-run CNF.
    Failure to accept includes a timeout. -/
theorem universalCNF : (∀ z, ¬ sat (Sum.elim x z) (compile M n B false)) ↔
    AcceptsWithin M B x := by
  rw [← not_exists,nonacceptsCNF,not_not]

end Sparse.Tableau
