import Proof136.Register
import Proof136.StackBounds

namespace Sparse.Horizon
open Stack
variable {n s : ℕ} {A : Type}

/-- Adapted from MCSP-135's write, one-bit answer and clear controller.
    The continuation has no access to the matrix witness or to unread input. -/
abbrev BatchPlan (n s : ℕ) (A : Type) := Plan (Task n (codeLen n s)) A
abbrev Language := List Bool → Bool
def useBit (n s : ℕ) (O : Language) (q : Task n (codeLen n s)) := O (wire q)

inductive Port (n s : ℕ) (A : Type)
  | ready (p : BatchPlan n s A)
  | write (k : Bool → BatchPlan n s A) (rev todo : List Bool)
  | clear (k : Bool → BatchPlan n s A) (rev : List Bool) (b : Bool)

def tickPort (O : Language) : Port n s A → Port n s A
  | .ready (.done a) => .ready (.done a)
  | .ready (.ask q k) => .write k [] (wire q)
  | .write k w (b::u) => .write k (b::w) u
  | .write k w [] => .clear k w (O w.reverse)
  | .clear k (_::w) b => .clear k w b
  | .clear k [] b => .ready (k b)

def fitsPort : Port n s A → Prop
  | .ready _ => True
  | .write _ w u => w.length+u.length ≤ bitsLimit n s
  | .clear _ w _ => w.length ≤ bitsLimit n s

def charges : Port n s A → ℕ
  | .write _ _ [] => 1
  | _ => 0

inductive Trace (O : Language) : Port n s A → ℕ → ℕ → Port n s A → Prop
  | stop {x} : fitsPort x → Trace O x 0 0 x
  | next {x t c z} : fitsPort x → Trace O (tickPort O x) t c z →
      Trace O x (t+1) (charges x + c) z

variable (O : Language)
theorem joinTrace {x y z : Port n s A} {t u i j} (h : Trace O x t i y)
    (g : Trace O y u j z) : Trace O x (t+u) (i+j) z := by
  induction h with
  | stop => simpa using g
  | next ok _ ih => rw [Nat.succ_add,Nat.add_assoc]; exact .next ok (ih g)

theorem clearPort (k : Bool → BatchPlan n s A) (w : List Bool) (b : Bool)
    (h : w.length ≤ bitsLimit n s) :
    Trace O (.clear k w b) (w.length+1) 0 (.ready (k b)) := by
  induction w with
  | nil => exact .next (x:=.clear k [] b) (c:=0) h (.stop trivial)
  | cons a w ih =>
    rw [List.length_cons] at h
    exact .next (x:=.clear k (a::w) b) (c:=0) h (ih (by omega))

theorem sendPort (k : Bool → BatchPlan n s A) (w u : List Bool)
    (h : w.length + u.length ≤ bitsLimit n s) :
    Trace O (.write k w u) (w.length+2*u.length+2) 1
      (.ready (k (O (w.reverse ++ u)))) := by
  induction u generalizing w with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    exact .next (x:=.write k w []) (c:=0) h (clearPort O k w _ h)
  | cons b u ih =>
    rw [List.length_cons] at h
    have r := ih (b::w) (by rw [List.length_cons]; omega)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at r ⊢
    rw [show w.length+2*(u.length+1)+2 = w.length+1+2*u.length+2+1 by omega]
    exact .next (x:=.write k w (b::u)) (c:=1) h r

def traffic (p : BatchPlan n s A) : ℕ :=
  match p with
  | .done _ => 0
  | .ask q k => (wire q).length + traffic (k (O (wire q)))

def SafePath (p : BatchPlan n s A) :=
  Only (useBit n s O) (fun q => Shape q ∧ (wire q).length ≤ bitsLimit n s) p

theorem channel (p : BatchPlan n s A) (h : SafePath O p) :
    let r := play (useBit n s O) p
    traffic O p ≤ r.2 * bitsLimit n s ∧
    Trace O (.ready p) (2*traffic O p+3*r.2) r.2 (.ready (.done r.1)) := by
  induction p with
  | done a =>
    simp only [traffic,play,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
    exact ⟨le_rfl,.stop trivial⟩
  | ask q k ih =>
    rw [SafePath,Only] at h
    obtain ⟨hb,ht⟩ := ih _ h.2
    have tr := sendPort O k [] (wire q) (by simpa using h.1.2)
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] at tr
    simp only [play,traffic]
    constructor
    · rw [Nat.succ_mul]
      exact (Nat.add_le_add h.1.2 hb).trans_eq (Nat.add_comm _ _)
    · have a := joinTrace O tr ht
      have b := Trace.next (x:=Port.ready (.ask q k)) (O:=O) trivial a
      simp only [charges,Nat.zero_add,useBit] at b ⊢
      have eq (x y z : ℕ) : 2*(x+y)+3*(z+1) = 2*x+2+(2*y+3*z)+1 := by omega
      rw [eq]
      rw [Nat.add_comm 1 _] at b
      exact b

end Sparse.Horizon
