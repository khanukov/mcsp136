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

def base (p : Checkpoint n L) : Request n L := .count p.log (limit p.u)

def refRequest : Task n L → Request n L
  | .pick p _ _ _ | .point p _ => base p

abbrev Witness (q : Task n L) := Word n × ProofBits (refRequest q)

def test (D : Instance n L) : (q : Task n L) → Witness q → Challenge n L → Bool
  | .pick p t r v, z, y =>
    let c := z.2.1
    agrees r v c && decide (t ≤ 2^n) && fits D p.log c && history D p c y.1 &&
      challenge (off D p.log t c) (limit p.u) z.2.2.2 y
  | .point p t, z, y =>
    let x := addrD n z.1
    decide (x.val < t) && decide (x.val < p.i) && decide (Eligible L x) &&
      challenge (on D p x) (limit p.u) z.2.2.2 y

def dummy (x : Addr n) : Challenge n L :=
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
  let y0 : Challenge n L := dummy ⟨0,by positivity⟩
  cases q with
  | pick p t r v =>
    simp only [test,Yes,Bool.and_eq_true,agrees,decide_eq_true_eq,histSpec]
    constructor
    · rintro ⟨⟨w,c,b,H⟩,hy⟩
      obtain ⟨⟨⟨⟨ext,ht⟩,hc⟩,_⟩,_⟩ := hy y0
      exact ⟨c,ext,ht,hc,fun x => (hy (dummy x)).1.2,
        (gameSmall _ _ (offSpec D p.log t c) _).mp ⟨H,fun y => (hy y).2⟩⟩
    · rintro ⟨c,ext,ht,hc,past,small⟩
      obtain ⟨H,h⟩ := (gameSmall _ _ (offSpec D p.log t c) _).mpr small
      exact ⟨⟨fun _ => false,c,fun _ => false,H⟩,fun y => ⟨⟨⟨⟨ext,ht⟩,hc⟩,past y.1⟩,h y⟩⟩
  | point p t =>
    simp only [test,Yes,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨w,c,b,H⟩,hy⟩
      exact ⟨addrD n w,(hy y0).1.1.1,(hy y0).1.1.2,(hy y0).1.2,
        (gameSmall _ _ (onSpec D p (addrD n w)) _).mp ⟨H,fun y => (hy y).2⟩⟩
    · rintro ⟨x,u,lt,key,small⟩
      obtain ⟨w,rfl⟩ := addrOnto n x
      obtain ⟨H,h⟩ := (gameSmall _ _ (onSpec D p (addrD n w)) _).mpr small
      exact ⟨⟨w,fun _ => false,fun _ => false,H⟩,fun y => ⟨⟨⟨u,lt⟩,key⟩,h y⟩⟩

theorem limitBound (p : Checkpoint n L) (h : Bounded p) : limit p.u ≤ 2^L+1 :=
  Nat.succ_le_succ ((show shrink p.u ≤ p.u by unfold shrink; omega).trans h.2.1)

theorem refSize (q : Task n L) (hq : Shape q) : ValidSize (refRequest q) := by
  cases q with
  | pick p t r v => exact ⟨hq.1.1,limitBound p hq.1⟩
  | point p t => exact ⟨hq.1.1,limitBound p hq.1⟩

def decode (q : Task n L) : Word (n+firstBits n L) → Witness q :=
  pairD id (firstD (refRequest q))

def checkBits (q : Task n L) (w : Word (n+firstBits n L)) (y : Word (secondBits n L)) :=
  test D q (decode q w) (secondD n L y)

theorem checkSpec (q : Task n L) (hq : Shape q) :
    judge D q = true ↔ ∃ w : Word (n+firstBits n L), ∀ y : Word (secondBits n L),
      checkBits D q w y = true := by
  rw [judgeYes,← testSpec]
  constructor
  · rintro ⟨z,h⟩
    have sur : Function.Surjective (decode q) :=
      pairOnto Function.surjective_id (firstOnto _ (refSize q hq))
    obtain ⟨w,rfl⟩ := sur z
    exact ⟨w,fun y => h (secondD _ _ y)⟩
  · rintro ⟨w,h⟩
    refine ⟨decode q w,fun y => ?_⟩
    obtain ⟨v,rfl⟩ := secondOnto _ _ y
    exact h v

end Sparse.Horizon
