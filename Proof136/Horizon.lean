import Proof136.Slim
import Proof136.SparseInputs

namespace Sparse.Horizon
open Finset
variable {n L : ℕ}

structure Checkpoint (n L : ℕ) where
  log : Log n L
  u : ℕ
  i : ℕ
  old : Word L
  last : Bool

structure Active (n L : ℕ) where
  log : Log n L
  u : ℕ
  code : Word L
  stop : ℕ

def shrink (u : ℕ) := 8*u/15
def limit (u : ℕ) := shrink u + 1

def known (D : Instance n L) (p : Checkpoint n L) (x : Addr n) :=
  if x.val+1 = p.i then p.last else D.eval p.old x

def dissent (D : Instance n L) (l : Log n L) (c : Word L) (t : ℕ) (x : Addr n) :=
  (space D l).filter fun g => x.val < t ∧ Eligible L x ∧ D.eval g x ≠ D.eval c x

def support (D : Instance n L) (p : Checkpoint n L) (x : Addr n) :=
  (space D p.log).filter fun g => D.eval g x = known D p x

def Ready (D : Instance n L) (p : Checkpoint n L) (t : ℕ) (c : Word L) :=
  t ≤ 2^n ∧ fits D p.log c = true ∧
  (∀ x : Addr n, x.val < p.i → D.eval c x = known D p x) ∧
  Slim (dissent D p.log c t) (limit p.u)

def Light (D : Instance n L) (p : Checkpoint n L) (x : Addr n) :=
  x.val < p.i ∧ Eligible L x ∧
  Slim (fun _ : Addr n => support D p x) (limit p.u)

inductive Task (n L : ℕ)
  | pick (p : Checkpoint n L) (t : ℕ) (r : List (Fin L)) (v : Word L)
  | point (p : Checkpoint n L) (t : ℕ)

def Yes (D : Instance n L) : Task n L → Prop
  | .pick p t r v => ∃ c, Extends r v c ∧ Ready D p t c
  | .point p t => ∃ x : Addr n, x.val < t ∧ Light D p x

noncomputable def judge (D : Instance n L) (q : Task n L) : Bool := by
  classical exact decide (Yes D q)

@[simp] theorem judgeYes (D : Instance n L) (q : Task n L) :
    judge D q = true ↔ Yes D q := by
  classical simp [judge]

def Bounded (p : Checkpoint n L) :=
  p.log.length ≤ 2*L+1 ∧ p.u ≤ 2^L ∧ p.i ≤ 2^n

def Shape : Task n L → Prop
  | .pick p t r _ => Bounded p ∧ t ≤ 2^n+1 ∧ r.length ≤ L
  | .point p t => Bounded p ∧ t ≤ 2^n

def pick (p : Checkpoint n L) (t : ℕ) := Task.pick p t (List.finRange L) (fun _ => false)
def boundary (p : Checkpoint n L) (i : ℕ) := pick p (grid n L i)
def point (p : Checkpoint n L) (i : ℕ) := Task.point p (grid n L (extent n L-i))

variable (D : Instance n L) (f : Table n)
@[simp] theorem pickYes (p : Checkpoint n L) (t : ℕ) :
    judge D (pick p t) = true ↔ ∃ c, Ready D p t c := by
  simp [pick,Yes,Extends]
@[simp] theorem pointYes (p : Checkpoint n L) :
    judge D (point p 0) = true ↔ ∃ x, Light D p x := by
  simp [point,Yes,Fin.isLt]

def Potential (L k u : ℕ) := 2^k * u^2 ≤ 2^(2*L)

theorem decrease (k u : ℕ) (h : Potential L k u) : Potential L (k+1) (shrink u) := by
  have le : 15*shrink u ≤ 8*u := by unfold shrink; omega
  have sq := Nat.pow_le_pow_left le 2
  have gap : 2*(shrink u)^2 ≤ u^2 := by nlinarith
  unfold Potential
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ gap).trans h

theorem steps {k u : ℕ} (h : Potential L k u) (pos : 0 < u) : k ≤ 2*L := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  exact (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans h

def Fresh (l : Log n L) := ∀ e ∈ l, e.old = fun _ _ => false

structure Past (p : Checkpoint n L) : Prop where
  bounded : Bounded p
  upper : (space D p.log).card ≤ p.u
  pot : Potential L p.log.length p.u
  keep : ∀ c, Solves D f c → fits D p.log c = true
  read : ∀ x : Addr n, x.val < p.i → known D p x = f x
  fresh : Fresh p.log

structure Live (i : ℕ) (a : Active n L) : Prop where
  upper : (space D a.log).card ≤ a.u
  cap : a.u ≤ 2^L
  pot : Potential L a.log.length a.u
  keep : ∀ c, Solves D f c → fits D a.log c = true
  member : fits D a.log a.code = true
  exactPast : ∀ x : Addr n, x.val < i → D.eval a.code x = f x
  small : Slim (dissent D a.log a.code a.stop) (limit a.u)
  barrier : ∀ c, Solves D f c → a.stop < 2^n →
    ¬ Slim (dissent D a.log c (a.stop+1)) (limit a.u)
  fresh : Fresh a.log
  validStop : a.stop ≤ 2^n

def Inv (i : ℕ) : Option (Active n L) → Prop
  | none => ¬ ∃ c, Solves D f c
  | some a => Live D f i a

theorem depth {i : ℕ} {a : Active n L} (h : Live D f i a) : a.log.length ≤ 2*L := by
  have ep := (membership D a.log _).mpr h.member
  exact steps h.pot (lt_of_lt_of_le (card_pos.mpr ⟨_,ep⟩) h.upper)

def blank (n L : ℕ) : Checkpoint n L := ⟨[],2^L,0,fun _ => false,false⟩

theorem initial : Past D f (blank n L) := by
  refine ⟨by simp [Bounded,blank],?_,?_,?_,by simp [blank],by simp [Fresh,blank]⟩
  · simpa [blank,Fintype.card_fun] using card_le_univ (space D [])
  · simp [Potential,blank,← pow_mul,mul_comm L 2]
  · intro c h
    simp [fits,blank,h.1]

theorem restrictSmall (S : Addr n → Finset (Word L)) (M : ℕ)
    (h : Slim S M) (x : Addr n) : Slim (fun _ : Addr n => S x) M := by
  unfold Slim at *
  split at h
  · rw [if_pos (by omega)]
    exact ⟨h.1,fun _ => h.2 x⟩
  · rw [if_neg (by omega)]
    obtain ⟨H,b⟩ := h
    exact ⟨H,fun _ => b x⟩

def observe (a : Active n L) (x : Addr n) (b : Bool) : Checkpoint n L :=
  ⟨a.log,a.u,x.val+1,a.code,b⟩

theorem observed {a : Active n L} (x : Addr n) (h : Live D f x.val a) :
    Past D f (observe a x (f x)) := by
  refine ⟨⟨(depth D f h).trans (Nat.le_succ _),h.cap,x.isLt⟩,h.upper,h.pot,h.keep,?_,h.fresh⟩
  intro y hy
  simp only [known,observe] at *
  split
  · have : x = y := Fin.ext (by omega)
    rw [this]
  · exact h.exactPast y (by omega)

def record (D : Instance n L) (p : Checkpoint n L) (x : Addr n) : Checkpoint n L :=
  { p with log := ⟨x,known D p x,fun _ _ => false⟩ :: p.log, u := shrink p.u }

theorem recordSpace (p : Checkpoint n L) (w : Addr n) :
    space D (record D p w).log = support D p w := by
  ext g
  simp [record,support,fits,and_assoc,and_comm,and_left_comm]

theorem recorded {p : Checkpoint n L} (hp : Past D f p) (le : p.log.length ≤ 2*L)
    {w : Addr n} (hw : Light D p w) : Past D f (record D p w) := by
  have z := hp.bounded
  refine ⟨⟨by simp [record,le],?_,z.2.2⟩,?_,decrease _ _ hp.pot,?_,hp.read,?_⟩
  · change shrink p.u ≤ _
    exact (show shrink p.u ≤ p.u by unfold shrink; omega).trans z.2.1
  · rw [recordSpace]
    exact Nat.le_of_lt_succ (slimSound _ _ hw.2.2 w)
  · intro c hc
    rw [← membership,recordSpace,support,mem_filter,membership]
    exact ⟨hp.keep _ hc,(hc.2 _).trans (hp.read _ hw.1).symm⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · rfl
    · exact hp.fresh e mem
end Sparse.Horizon
