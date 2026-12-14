import Proof136.SlimProgram
import Proof136.Polynomial

namespace Sparse.Horizon
open Stack
variable {d n s L : ℕ}

def earlier (x : Tape d n) (t : ℕ) := lt (val x) (literal (n+2) t)

theorem safeLiteral {m : ℕ} (le : m ≤ 2^n+1) : m < 2^(n+2) := by
  rw [pow_add]
  have := Nat.two_pow_pos n
  omega

theorem earlierSpec (ρ : Word d) (x : Tape d n) {t : ℕ} (le : t ≤ 2^n+1) :
    (ev ρ (earlier x t)).b = decide ((addressOf ρ x).val < t) := by
  simp only [earlier,lt,ev,valSpec,literalSpec ρ t (safeLiteral le),bop,cellNum,cellBit]
  rfl

def replay (p : Checkpoint n (codeLen n s)) (x : Tape d n) : E d :=
  .mux (eqn (.unary .inc (val x)) (literal (n+2) p.i)) (.lit p.last) (atAddr (fixed p.old) x)

theorem replaySpec (ρ : Word d) (p : Checkpoint n (codeLen n s)) (hp : Bounded p)
    (x : Tape d n) :
    (ev ρ (replay p x)).b = known (circuits n s) p (addressOf ρ x) := by
  have he : number (bits ρ x) = (addressOf ρ x).val := rfl
  simp only [replay,known,eqn,ev,valSpec,literalSpec ρ _ (safeLiteral (hp.2.2.trans (Nat.le_succ _))),
    bop,uop,cellNum,cellBit,decide_eq_true_eq,he]
  split
  · rfl
  · rw [atSpec,fixedBits]

def lightBits (L : ℕ) (x : Tape d n) :=
  lt (sumOf (List.finRange n) (fun i => .unary .indicator (ref (x i)))) (small (quota n L+1))

theorem lightSpec (ρ : Word d) (L : ℕ) (x : Tape d n) :
    (ev ρ (lightBits L x)).b = decide (Eligible L (addressOf ρ x)) := by
  have h : (fun j : Fin n => (addressOf ρ x).val.testBit j.val) = bits ρ x :=
    (Tableau.wordIndex n).symm_apply_apply _
  have e (j : Fin n) : (addressOf ρ x).val.testBit j.val = plug ρ (x j) := congrFun h j
  simp only [lightBits,lt,ev,bop,cellBit,smallSpec,cellNum,
    sumFin _ _ (List.nodup_finRange _) List.mem_finRange,uop,readRef,Finset.sum_boole,
    Nat.cast_id,Eligible,ones,e,Nat.lt_succ_iff]

theorem lightCost (L : ℕ) (x : Tape d n) : size (lightBits L x) ≤ 4*n+2*L+4 := by
  have q : quota n L ≤ n+2*L := by
    unfold quota
    have := Nat.div_le_self L (width n 0)
    split <;> omega
  have a := foldCost (N:=2) .add (.zero : E d) (List.finRange n)
    (fun i => .unary .indicator (ref (x i))) (by intro; simp [size])
  simp only [lightBits,lt,size,smallSize,sumOf,List.length_finRange] at *
  omega

def offExpr (l : Log n (codeLen n s)) (t : ℕ) (c : Candidate d n s)
    (x : Tape d n) (g : Candidate d n s) :=
  conj (conj (conj (meets l g) (earlier x t)) (lightBits (codeLen n s) x)) (Stack.flip (same (atAddr g x) (atAddr c x)))

def onExpr (p : Checkpoint n (codeLen n s)) (x : Tape d n) (g : Candidate d n s) :=
  conj (meets p.log g) (same (atAddr g x) (replay p x))

theorem offEval (ρ : Word d) (l : Log n (codeLen n s)) (t : ℕ) (le : t ≤ 2^n+1)
    (c : Candidate d n s) (x : Tape d n) (g : Candidate d n s) :
    (ev ρ (offExpr l t c x g)).b =
      off (circuits n s) l t (bits ρ c) (addressOf ρ x) (bits ρ g) := by
  simp only [offExpr,conj,Stack.flip,same,ev,bop,uop,cellBit,meetsSpec,earlierSpec ρ x le,lightSpec,atSpec,off]

theorem onEval (ρ : Word d) (p : Checkpoint n (codeLen n s)) (hp : Bounded p)
    (x y : Tape d n) (g : Candidate d n s) :
    (ev ρ (onExpr p x g)).b =
      on (circuits n s) p (addressOf ρ x) (addressOf ρ y) (bits ρ g) := by
  simp only [onExpr,conj,same,ev,bop,cellBit,meetsSpec,atSpec,replaySpec ρ p hp,on]

def addrPins (z : Tape d (n+pWidth n L)) := front (a:=n) (b:=pWidth n L) z
def auxPins (z : Tape d (n+pWidth n L)) := back (a:=n) (b:=pWidth n L) z

def expression (q : Task n (codeLen n s)) (z : Tape d (n+pWidth n (codeLen n s)))
    (y : Tape d (yWidth n (codeLen n s))) : E d :=
  let w := addrPins z
  let b := auxPins z
  let c := tinyProofCode b
  let x := tinyQueryX y
  let gameAt := fun P M => tinyGame P M (tinyProofKeys b) (tinyQueryW y) (tinyQueryA y) (tinyQueryZ y)
  match q with
  | .pick p t r v =>
    conj (conj (conj (conj (matchPins (List.finRange _) r v c) (.lit (decide (t ≤ 2^n))))
      (meets p.log c)) (impl (earlier x p.i) (same (atAddr c x) (replay p x))))
      (gameAt (offExpr p.log t c x) (limit p.u))
  | .point p t =>
    conj (conj (conj (earlier w t) (earlier w p.i)) (lightBits (codeLen n s) w))
      (gameAt (onExpr p w) (limit p.u))

theorem expressionSpec (ρ : Word d) (q : Task n (codeLen n s)) (hq : Shape q)
    (z : Tape d (n+pWidth n (codeLen n s))) (y : Tape d (yWidth n (codeLen n s))) :
    (ev ρ (expression q z y)).b = checkBits (circuits n s) q (bits ρ z) (bits ρ y) := by
  cases q with
  | pick p t r v =>
    have g := tinyGameEval ρ (offExpr p.log t (tinyProofCode (auxPins z)) (tinyQueryX y))
      (off (circuits n s) p.log t (bits ρ (tinyProofCode (auxPins z)))) (tinyQueryX y)
      (offEval ρ p.log t hq.2.1 _ _) (limitBound p hq.1)
      (tinyProofKeys (auxPins z)) (tinyQueryW y) (tinyQueryA y) (tinyQueryZ y)
    simp only [expression,conj,impl,same,ev,bop,uop,cellBit,g,matchSpec ρ _ List.mem_finRange,
      meetsSpec,earlierSpec ρ _ (hq.1.2.2.trans (Nat.le_succ _)),atSpec,replaySpec ρ p hq.1]
    rfl
  | point p t =>
    have g := tinyGameEval ρ (onExpr p (addrPins z))
      (on (circuits n s) p (addressOf ρ (addrPins z))) (tinyQueryX y)
      (onEval ρ p hq.1 _ _) (limitBound p hq.1)
      (tinyProofKeys (auxPins z)) (tinyQueryW y) (tinyQueryA y) (tinyQueryZ y)
    simp only [expression,conj,ev,bop,cellBit,g,lightSpec,
      earlierSpec ρ _ (hq.2.trans (Nat.le_succ _)),earlierSpec ρ _ (hq.1.2.2.trans (Nat.le_succ _))]
    rfl
def fibreCost (n s : ℕ) := fitCost n s + 2*netCost n s + 16*n + 2*codeLen n s + 48
def programLimit (n s : ℕ) :=
  let L := codeLen n s
  tinyGameCost n L (fibreCost n s) + fibreCost n s + 4*(n+L) + 20

theorem offCost (l : Log n (codeLen n s)) (le : l.length ≤ 2*codeLen n s+1) (t : ℕ)
    (c : Candidate d n s) (x : Tape d n) (g : Candidate d n s) :
    size (offExpr l t c x g) ≤ fibreCost n s := by
  have a := meetsCost l le g
  have b := atCost c x
  have e := atCost g x
  have k := lightCost (codeLen n s) x
  simp only [offExpr,conj,Stack.flip,same,earlier,lt,literal,size,valSize,fibreCost]
  omega

theorem onCost (p : Checkpoint n (codeLen n s)) (h : Bounded p) (x : Tape d n)
    (g : Candidate d n s) : size (onExpr p x g) ≤ fibreCost n s := by
  have a := meetsCost p.log h.1 g
  have b := atCost g x
  have e := atCost (fixed p.old) x
  simp only [onExpr,conj,same,replay,eqn,literal,size,valSize,fibreCost]
  omega

theorem expressionCost (q : Task n (codeLen n s)) (hq : Shape q)
    (z : Tape d (n+pWidth n (codeLen n s))) (y : Tape d (yWidth n (codeLen n s))) :
    size (expression q z y) ≤ programLimit n s := by
  cases q with
  | pick p t r v =>
    have g := tinyGameBound _ (offCost p.log hq.1.1 t (tinyProofCode (auxPins z)) (tinyQueryX y))
      (limit p.u) (tinyProofKeys (auxPins z)) (tinyQueryW y) (tinyQueryA y) (tinyQueryZ y)
    have a := matchCost (List.finRange _) r v (tinyProofCode (auxPins z))
    have b := meetsCost p.log hq.1.1 (tinyProofCode (auxPins z))
    have e := atCost (tinyProofCode (auxPins z)) (tinyQueryX y)
    have f := atCost (fixed p.old) (tinyQueryX y)
    simp only [expression,programLimit,conj,impl,same,earlier,lt,replay,eqn,literal,
      size,valSize,List.length_finRange,fibreCost] at *
    omega
  | point p t =>
    have g := tinyGameBound _ (onCost p hq.1 (addrPins z)) (limit p.u)
      (tinyProofKeys (auxPins z)) (tinyQueryW y) (tinyQueryA y) (tinyQueryZ y)
    have a := lightCost (codeLen n s) (addrPins z)
    simp only [expression,programLimit,conj,earlier,lt,literal,size,valSize,List.length_finRange,fibreCost] at *
    omega

def wire (q : Task n (codeLen n s)) :=
  let a := n+pWidth n (codeLen n s)
  let b := yWidth n (codeLen n s)
  issue a b (expression q (first a b) (second a b))

def oracleBit (n s : ℕ) (q : Task n (codeLen n s)) := fixedLanguage (wire q)
def bitsLimit (n s : ℕ) :=
  wireCost (n+pWidth n (codeLen n s)+yWidth n (codeLen n s)) (programLimit n s)

theorem wireSpec (q : Task n (codeLen n s)) (hq : Shape q) :
    oracleBit n s q = judge (circuits n s) q := by
  apply Bool.eq_iff_iff.mpr
  unfold oracleBit wire
  rw [issueSpec,checkSpec _ q hq]
  simp only [expressionSpec _ q hq,firstRead,secondRead]

theorem wireBound (q : Task n (codeLen n s)) (hq : Shape q) :
    (wire q).length ≤ bitsLimit n s := issueCost _ (expressionCost q hq _ _)

theorem runs {A : Type} (p : Plan (Task n (codeLen n s)) A)
    (h : Only (judge (circuits n s)) Shape p) :
    play (oracleBit n s) p = play (judge (circuits n s)) p ∧
    Only (oracleBit n s) (fun q => Shape q ∧ (wire q).length ≤ bitsLimit n s) p := by
  induction p with
  | done => simp only [play,Only,and_self]
  | ask q k ih =>
    rw [Only] at h
    obtain ⟨e,h'⟩ := ih _ h.2
    simp only [play,Only,wireSpec q h.1,e]
    exact ⟨trivial,⟨h.1,wireBound q h.1⟩,h'⟩

local infixl:65 " ⊞ " => plusPoly
local infixl:70 " ⊠ " => timesPoly
local notation "C" => constantPoly

theorem fibrePoly : Poly fibreCost := fitPoly ⊞ C 2 ⊠ netPoly ⊞ C 16 ⊠ nPoly ⊞ C 2 ⊠ codePoly ⊞ C 48
theorem programPoly : Poly programLimit :=
  tinyGamePoly fibrePoly ⊞ fibrePoly ⊞ C 4 ⊠ (nPoly ⊞ codePoly) ⊞ C 20
theorem bitsPoly : Poly bitsLimit := by
  have d : Poly (fun n s => n+pWidth n (codeLen n s)+yWidth n (codeLen n s)) := by
    simp only [Nat.add_assoc]
    exact nPoly ⊞ tinyArgPoly
  exact C 1 ⊞ (d ⊞ C 2 ⊞ (programPoly ⊞ C 1 ⊞ programPoly ⊠ (C 19 ⊞ d)))

theorem countPoly : Poly (fun n s => total n (codeLen n s)) := by
  have b : Poly (fun n s => depthBits n (codeLen n s)) := by
    obtain ⟨k,h⟩ := C 2 ⊠ codePoly
    exact ⟨k,fun n s => (depthBound n _).trans (h n s)⟩
  have a := codePoly ⊞ b ⊞ C 2
  exact a ⊞ (C 2 ⊠ codePoly ⊞ C 1) ⊠ (b ⊞ C 1 ⊞ a)

end Sparse.Horizon
