import Proof136.Client

namespace Sparse.Horizon
open Finset
variable {n L : ℕ}

def off (D : Instance n L) (l : Log n L) (t : ℕ) (c : Word L)
    (x : Addr n) (g : Word L) :=
  fits D l g && decide (x.val < t) && decide (Eligible L x) && !(D.eval g x == D.eval c x)

def on (D : Instance n L) (p : Checkpoint n L) (x : Addr n) (_ : Addr n) (g : Word L) :=
  fits D p.log g && (D.eval g x == known D p x)

def history (D : Instance n L) (p : Checkpoint n L) (c : Word L) (x : Addr n) :=
  !decide (x.val < p.i) || (D.eval c x == known D p x)

abbrev Contest (n L : ℕ) :=
  Addr n × Word L × Tuple n L × (Fin (trials n L) → Tuple n L)

def contest (P : Addr n → Word L → Bool) (M : ℕ) (H : Family n L M)
    (y : Contest n L) : Bool :=
  let x := y.1
  let a := y.2.2.1
  let z := y.2.2.2
  if M ≤ 1 then decide (M = 1) && !(P x y.2.1)
  else decide ((∀ i, P x (a i) = true) → ∃ j : Fin (trials n L),
    (∀ i, P x (z j i) = true) →
      imageAt (H j) a = imageAt (H j) (z j) → a = z j)

theorem slimGame (S : Addr n → Finset (Word L)) (P : Addr n → Word L → Bool)
    (spec : ∀ x c, P x c = true ↔ c ∈ S x) (M : ℕ) :
    (∃ H : Family n L M, ∀ y, contest P M H y = true) ↔ Slim S M := by
  let x0 : Addr n := ⟨0,by positivity⟩
  let c0 : Word L := fun _ => false
  let a0 : Tuple n L := fun _ => c0
  let z0 : Fin (trials n L) → Tuple n L := fun _ => a0
  by_cases h : M ≤ 1
  · rw [Slim,if_pos h]
    constructor
    · rintro ⟨H,e⟩
      have f (x c) : M = 1 ∧ P x c = false := by
        simpa [contest,h] using e (x,c,a0,z0)
      exact ⟨(f x0 c0).1,fun x c hc => Bool.eq_false_iff.mp (f x c).2 ((spec x c).mpr hc)⟩
    · rintro ⟨r,v⟩
      refine ⟨fun _ _ => 0,fun y => ?_⟩
      have e := Bool.eq_false_iff.mpr (mt (spec y.1 y.2.1).mp (v _ _))
      simp [contest,h,r,e]
  · rw [Slim,if_neg h]
    constructor
    · rintro ⟨H,e⟩
      refine ⟨H,fun x a z => ?_⟩
      simpa only [contest,if_neg h,decide_eq_true_eq,spec,isolated] using e (x,c0,a,z)
    · rintro ⟨H,e⟩
      refine ⟨H,fun y => ?_⟩
      simpa only [contest,if_neg h,decide_eq_true_eq,spec,isolated] using e y.1 y.2.2.1 y.2.2.2


def thresholdAt : Task n L → ℕ
  | .pick p _ _ _ | .point p _ => limit p.u

abbrev Witness (q : Task n L) := Word n × Word L × Family n L (thresholdAt q)

def test (D : Instance n L) : (q : Task n L) → Witness q → Contest n L → Bool
  | .pick p t r v, z, y =>
    let c := z.2.1
    agrees r v c && decide (t ≤ 2^n) && fits D p.log c && history D p c y.1 &&
      contest (off D p.log t c) (limit p.u) z.2.2 y
  | .point p t, z, y =>
    let x := addrD n z.1
    decide (x.val < t) && decide (x.val < p.i) && decide (Eligible L x) &&
      contest (on D p x) (limit p.u) z.2.2 y

def dummy (x : Addr n) : Contest n L :=
  (x,fun _ => false,fun _ _ => false,fun _ _ _ => false)

variable (D : Instance n L)
theorem offSpec (l : Log n L) (t : ℕ) (c : Word L) (x : Addr n) (g : Word L) :
    off D l t c x g = true ↔ g ∈ dissent D l c t x := by
  simp [off,dissent,and_assoc]

theorem onSpec (p : Checkpoint n L) (x y : Addr n) (g : Word L) :
    on D p x y g = true ↔ g ∈ support D p x := by
  simp [on,support]

theorem histSpec (p : Checkpoint n L) (c : Word L) (x : Addr n) :
    history D p c x = true ↔ (x.val < p.i → D.eval c x = known D p x) := by
  by_cases h : x.val < p.i <;> simp [history,h]

theorem testSpec (q : Task n L) :
    (∃ z : Witness q, ∀ y, test D q z y = true) ↔ Yes D q := by
  let y0 : Contest n L := dummy ⟨0,by positivity⟩
  cases q with
  | pick p t r v =>
    simp only [test,Yes,Bool.and_eq_true,agrees,decide_eq_true_eq,histSpec]
    constructor
    · rintro ⟨⟨w,c,H⟩,hy⟩
      obtain ⟨⟨⟨⟨ext,ht⟩,hc⟩,_⟩,_⟩ := hy y0
      exact ⟨c,ext,ht,hc,fun x => (hy (dummy x)).1.2,
        (slimGame _ _ (offSpec D p.log t c) _).mp ⟨H,fun y => (hy y).2⟩⟩
    · rintro ⟨c,ext,ht,hc,past,small⟩
      obtain ⟨H,h⟩ := (slimGame _ _ (offSpec D p.log t c) _).mpr small
      exact ⟨⟨fun _ => false,c,H⟩,fun y => ⟨⟨⟨⟨ext,ht⟩,hc⟩,past y.1⟩,h y⟩⟩
  | point p t =>
    simp only [test,Yes,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨w,c,H⟩,hy⟩
      exact ⟨addrD n w,(hy y0).1.1.1,(hy y0).1.1.2,(hy y0).1.2,
        (slimGame _ _ (onSpec D p (addrD n w)) _).mp ⟨H,fun y => (hy y).2⟩⟩
    · rintro ⟨x,u,lt,key,small⟩
      obtain ⟨w,rfl⟩ := addrOnto n x
      obtain ⟨H,h⟩ := (slimGame _ _ (onSpec D p (addrD n w)) _).mpr small
      exact ⟨⟨w,fun _ => false,H⟩,fun y => ⟨⟨⟨u,lt⟩,key⟩,h y⟩⟩

theorem limitBound (p : Checkpoint n L) (h : Bounded p) : limit p.u ≤ 2^L+1 :=
  Nat.succ_le_succ ((show shrink p.u ≤ p.u by unfold shrink; omega).trans h.2.1)


def seedBits (n L : ℕ) := spanBits n L + (spanBits n L+2)
def pWidth (n L : ℕ) := L + seedBits n L * trials n L
def yWidth (n L : ℕ) := n + (L+(spanBits n L+spanBits n L*trials n L))

theorem fitsSeed (n L M : ℕ) : spanBits n L + rows n L M ≤ seedBits n L :=
  Nat.add_le_add_left (min_le_left _ _) _

def fromSeed (n L M : ℕ) (u : Word (seedBits n L)) : Key n L M := fun i =>
  toBit (u (Fin.castLE (fitsSeed n L M) i))

theorem ontoSeed (n L M : ℕ) : Function.Surjective (fromSeed n L M) := by
  intro v
  refine ⟨fun i => if h : i.val < spanBits n L + rows n L M then
        decide (v ⟨i.val,h⟩ = 1) else false, ?_⟩
  funext i
  have t : ∀ b : Toe.Bit, toBit (decide (b = 1)) = b := by decide
  simpa only [fromSeed,Fin.coe_castLE,dif_pos i.isLt] using t (v i)
def decode (q : Task n L) : Word (n+pWidth n L) → Witness q :=
  pairD id (pairD id (arrayD (trials n L) (fromSeed n L (thresholdAt q))))
def unpackY (n L : ℕ) : Word (yWidth n L) → Contest n L :=
  let f := arrayD (reps n L) (id : Word L → Word L)
  pairD (addrD n) (pairD id (pairD f (arrayD (trials n L) f)))
theorem ontoY (n L : ℕ) : Function.Surjective (unpackY n L) := by
  have h := arrayOnto (reps n L) (Function.surjective_id (α := Word L))
  exact pairOnto (addrOnto n) (pairOnto Function.surjective_id (pairOnto h (arrayOnto _ h)))

def checkBits (q : Task n L) (w : Word (n+pWidth n L)) (y : Word (yWidth n L)) :=
  test D q (decode q w) (unpackY n L y)

theorem checkSpec (q : Task n L) (_hq : Shape q) :
    judge D q = true ↔ ∃ w : Word (n+pWidth n L), ∀ y : Word (yWidth n L),
      checkBits D q w y = true := by
  rw [judgeYes,← testSpec]
  constructor
  · rintro ⟨z,h⟩
    have sur : Function.Surjective (decode q) :=
      pairOnto Function.surjective_id (pairOnto Function.surjective_id (arrayOnto _ (ontoSeed _ _ _)))
    obtain ⟨w,rfl⟩ := sur z
    exact ⟨w,fun y => h (unpackY _ _ y)⟩
  · rintro ⟨w,h⟩
    refine ⟨decode q w,fun y => ?_⟩
    obtain ⟨v,rfl⟩ := ontoY _ _ y
    exact h v

end Sparse.Horizon
