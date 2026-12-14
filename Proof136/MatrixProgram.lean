import Proof136.HashProgram

namespace Sparse.Stack

variable {d n s L a b : ℕ}
def front (u : Tape d (a+b)) : Tape d a := fun i => u (Fin.castAdd b i)
def back (u : Tape d (a+b)) : Tape d b := fun i => u (Fin.natAdd a i)
def col (u : Tape d (a*b)) (j : Fin b) : Tape d a := fun i => u (finProdFinEquiv (i,j))

def proofCode (p : Tape d (firstBits n L)) : Tape d L :=
  front (a:=L) (b:=K n * L + digits n L * (copies n L*L) * rounds n L) p

def proofPanel (p : Tape d (firstBits n L)) : Slate d n L := fun i j =>
  let r := back (a:=L) (b:=K n * L + digits n L * (copies n L*L) * rounds n L) p
  front (a:=K n*L) (b:=digits n L*(copies n L*L)*rounds n L) r (finProdFinEquiv (i,j))

def proofKeys (p : Tape d (firstBits n L)) : Keys d n L := fun i j =>
  let r := back (a:=L) (b:=K n * L + digits n L * (copies n L*L) * rounds n L) p
  let h := back (a:=K n*L) (b:=digits n L*(copies n L*L)*rounds n L) r
  col (a:=digits n L) (b:=copies n L*L) (col (a:=digits n L*(copies n L*L))
    (b:=rounds n L) h i) (finProdFinEquiv j)

def queryX (y : Tape d (secondBits n L)) : Tape d n :=
  front (a:=n) (b:=L+(L*copies n L+L*copies n L*rounds n L)) y
def queryW (y : Tape d (secondBits n L)) : Tape d L :=
  front (a:=L) (b:=L*copies n L+L*copies n L*rounds n L)
    (back (a:=n) (b:=L+(L*copies n L+L*copies n L*rounds n L)) y)
def blocks (y : Tape d (secondBits n L)) : Tape d (L*copies n L+L*copies n L*rounds n L) :=
  back (a:=L) (back (a:=n) (b:=L+(L*copies n L+L*copies n L*rounds n L)) y)
def queryA (y : Tape d (secondBits n L)) : Batch d n L :=
  col (a:=L) (b:=copies n L) (front (b:=L*copies n L*rounds n L) (blocks y))
def queryZ (y : Tape d (secondBits n L)) (i : Fin (rounds n L)) : Batch d n L :=
  col (a:=L) (b:=copies n L) (col (b:=rounds n L) (back (a:=L*copies n L) (blocks y)) i)

def program (u : Request n (codeLen n s))
    (p : Tape d (firstBits n (codeLen n s))) (y : Tape d (secondBits n (codeLen n s))) : E d :=
  let c := proofCode p
  let panel := proofPanel p
  let x := queryX y
  let playTest := fun P M => game P M (proofKeys p) (queryW y) (queryA y) (queryZ y)
  match u with
  | .live l => meets l c
  | .count l m => .binary .either (.lit (decide (m > 2^codeLen n s))) (playTest (meets l) m)
  | .synth l m r v =>
    conj (conj (matchPins (rect (K n) (codeLen n s)) r v (fun i => panel i.1 i.2))
      (allOf (List.finRange _) (fun i => meets l (panel i))))
      (playTest (dissent l panel x) m)
  | .finalCode state r v =>
    conj (conj (matchPins (List.finRange _) r v c) (check c))
      (same (atAddr c x) (past x state.log state.current))

theorem programSpec (ρ : Word d) (u : Request n (codeLen n s)) (hu : ValidSize u)
    (p : Tape d (firstBits n (codeLen n s))) (y : Tape d (secondBits n (codeLen n s))) :
    (ev ρ (program u p y)).b =
      verifier (circuits n s) u (bits ρ p) (bits ρ y) := by
  cases u with
  | live l => exact meetsSpec ρ l (proofCode p)
  | count l m =>
    have h := gameEval ρ (meets l) (fun _ => fits (circuits n s) l) (queryX y)
      (meetsSpec ρ l) hu.2 (proofKeys p) (queryW y) (queryA y) (queryZ y)
    simp only [program,ev,bop,cellBit,h]
    rfl
  | synth l m r v =>
    have h := gameEval ρ (dissent l (proofPanel p) (queryX y))
      (against (circuits n s) l (fun i => bits ρ (proofPanel p i.1) i.2)) (queryX y)
      (dissentSpec ρ l (proofPanel p) (queryX y)) hu.2.1
      (proofKeys p) (queryW y) (queryA y) (queryZ y)
    have a : (ev ρ (allOf (List.finRange _) (fun i => meets l (proofPanel p i)))).b =
        decide (∀ i, fits (circuits n s) l (bits ρ (proofPanel p i)) = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [allSpec,List.mem_finRange,true_implies,meetsSpec,decide_eq_true_eq]
    simp only [program,conj,ev,bop,cellBit,h,matchSpec ρ _ rectMem,a]
    rfl
  | finalCode st r v =>
    simp only [program,conj,same,ev,bop,cellBit,matchSpec ρ _ List.mem_finRange,
      checkSpec,atSpec,pastSpec]
    rfl

def budget (n s : ℕ) :=
  let L := codeLen n s
  fitCost n s + (gameCost n L (fitCost n s)+2) +
  ((1+K n*L*4)+(1+K n*(fitCost n s+1))+gameCost n L (dissentCost n s)+2) +
  ((1+L*4)+netCost n s+netCost n s+pastCost n s (2*L)+3)

theorem programCost (u : Request n (codeLen n s)) (hu : ValidSize u)
    (p : Tape d (firstBits n (codeLen n s))) (y : Tape d (secondBits n (codeLen n s))) :
    size (program u p y) ≤ budget n s := by
  cases u with
  | live l =>
    have h := meetsCost l hu (proofCode p)
    simp only [program,budget]
    omega
  | count l m =>
    have h := gameBound (meets l) (meetsCost l hu.1) m (proofKeys p) (queryW y) (queryA y) (queryZ y)
    simp only [program,budget,size]
    omega
  | synth l m r v =>
    have h := gameBound (dissent l (proofPanel p) (queryX y))
      (dissentBound l hu.1 (proofPanel p) (queryX y)) m (proofKeys p)
        (queryW y) (queryA y) (queryZ y)
    have a := matchCost (rect _ _) r v (fun i => proofPanel p i.1 i.2)
    rw [show (rect (K n) (codeLen n s)).length = K n*codeLen n s by simp [rect]] at a
    have b := foldCost .both (.lit true) (List.finRange (K n)) (fun i => meets l (proofPanel p i))
      (fun i => meetsCost l hu.1 (proofPanel p i))
    simp only [program,conj,size,budget,allOf,List.length_finRange] at *
    omega
  | finalCode st r v =>
    have a := matchCost (List.finRange _) r v (proofCode p)
    have b := checkCost (proofCode p)
    have c := atCost (proofCode p) (queryX y)
    have e := pastBound (queryX y) st.log st.current
    have g : pastCost n s st.log.length ≤ pastCost n s (2*codeLen n s) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hu.1) _
    simp only [program,conj,same,size,budget,List.length_finRange] at *
    omega
end Sparse.Stack
