import Proof136.NetProgram

namespace Sparse.Stack
open Finset
variable {d n s L : ℕ} {I : Type}

def same (a b : E d) := E.binary .same a b
def flip (a : E d) := E.unary .neg a
def meets (l : Log n (codeLen n s)) (c : Candidate d n s) :=
  conj (check c) (allOf l (fun e => same (atAddr c (loc e.x)) (.lit e.label)))

theorem meetsSpec (ρ : Word d) (l : Log n (codeLen n s)) (c : Candidate d n s) :
    (ev ρ (meets l c)).b = fits (circuits n s) l (bits ρ c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [meets,andSpec,checkSpec,allSpec,same,ev,bop,cellBit,atSpec,addressLoc,
    fits,Bool.and_eq_true,List.all_eq_true]

abbrev Slate (d n L : ℕ) := Fin (K n) → Tape d L
def votes (p : Slate d n (codeLen n s)) (x : Tape d n) :=
  lt (small (q n)) (sumOf (List.finRange _) (fun i => .unary .indicator (atAddr (p i) x)))

theorem voteSpec (ρ : Word d) (p : Slate d n (codeLen n s)) (x : Tape d n) :
    (ev ρ (votes p x)).b =
    vote (circuits n s).eval (fun i => bits ρ (p i)) (addressOf ρ x) := by
  simp only [votes,lt,ev,bop,cellBit,smallSpec,cellNum,
    sumFin _ _ (List.nodup_finRange _) List.mem_finRange,uop,atSpec,vote,sum_boole,Nat.cast_id]

def dissent (l : Log n (codeLen n s)) (p : Slate d n (codeLen n s))
    (x : Tape d n) (c : Candidate d n s) :=
  conj (meets l c) (flip (same (atAddr c x) (votes p x)))

theorem dissentSpec (ρ : Word d) (l : Log n (codeLen n s)) (p : Slate d n (codeLen n s))
    (x : Tape d n) (c : Candidate d n s) :
    (ev ρ (dissent l p x c)).b =
      against (circuits n s) l (fun i => bits ρ (p i.1) i.2)
        (addressOf ρ x) (bits ρ c) := by
  simp only [dissent,conj,flip,same,ev,bop,uop,cellBit,meetsSpec,atSpec,voteSpec]
  rfl

def past (x : Tape d n) : Log n (codeLen n s) → Panel n (codeLen n s) → E d
  | [],p => votes (fun i => fixed (p i)) x
  | e::l,p =>
    .mux (lt (val x) (val (loc e.x))) (past x l e.old)
      (.mux (eqn (val x) (val (loc e.x))) (.lit e.label) (votes (fun i => fixed (p i)) x))

theorem pastSpec (ρ : Word d) (x : Tape d n) (l : Log n (codeLen n s))
    (p : Panel n (codeLen n s)) :
    (ev ρ (past x l p)).b =
      readLog (circuits n s).eval (addressOf ρ x) l p := by
  induction l generalizing p with
  | nil => rw [past,voteSpec]; rfl
  | cons e l ih =>
    have hn : number (bits ρ (loc e.x)) = e.x.val := congrArg Fin.val (addressLoc ρ e.x)
    have hx : number (bits ρ x) = (addressOf ρ x).val := rfl
    simp only [past,readLog,ev,lt,eqn,valSpec,bop,cellNum,cellBit,decide_eq_true_eq,hn,hx,
      ← Fin.ext_iff,← Fin.lt_def]
    split
    · exact ih e.old
    · split
      · rfl
      · rw [voteSpec]; rfl

def matchPins [DecidableEq I] (is : List I) (r : List I) (v : I → Bool) (w : I → Pin d) :=
  allOf is fun i => if i ∈ r then .lit true else same (ref (w i)) (.lit (v i))

theorem matchSpec [DecidableEq I] [Fintype I] (ρ : Word d) (is : List I)
    (hm : ∀ i, i ∈ is) (r : List I) (v : I → Bool) (w : I → Pin d) :
    (ev ρ (matchPins is r v w)).b = agrees r v (fun i => plug ρ (w i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchPins,allSpec,hm,true_implies,agrees,decide_eq_true_eq]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ r <;> simp [hi,same,ev,bop]

def rect (a b : ℕ) := (List.finRange (a*b)).map finProdFinEquiv.symm
@[simp] theorem rectMem {a b : ℕ} (i : Fin a × Fin b) : i ∈ rect a b :=
  List.mem_map.mpr ⟨finProdFinEquiv i,List.mem_finRange _,finProdFinEquiv.symm_apply_apply i⟩
theorem rectNodup (a b : ℕ) : (rect a b).Nodup :=
  (List.nodup_finRange _).map finProdFinEquiv.symm.injective

def fitCost (n s : ℕ) := netCost n s + (1+(2*codeLen n s+1)*(netCost n s+3)) + 1
def voteCost (n s : ℕ) := (q n+1) + (1+K n*(netCost n s+2)) + 1
def dissentCost (n s : ℕ) := fitCost n s + netCost n s + voteCost n s + 3
def pastCost (n s k : ℕ) := voteCost n s + k*(voteCost n s+8*n+13)

theorem meetsCost (l : Log n (codeLen n s)) (h : l.length ≤ 2*codeLen n s+1)
    (c : Candidate d n s) : size (meets l c) ≤ fitCost n s := by
  have w := foldCost .both (.lit true) l
    (fun e => same (atAddr c (loc e.x)) (.lit e.label)) (N:=netCost n s+2)
    (by intro i; simp only [same,size]; have := atCost c (loc i.x); omega)
  have hw := Nat.mul_le_mul_right (netCost n s+3) h
  have := checkCost c
  simp only [meets,conj,allOf,size,fitCost] at *
  rw [show netCost n s+2+1 = netCost n s+3 by rfl] at w
  omega

theorem votesCost (p : Slate d n (codeLen n s)) (x : Tape d n) :
    size (votes p x) ≤ voteCost n s := by
  have w := foldCost .add .zero (List.finRange (K n))
    (fun i => E.unary .indicator (atAddr (p i) x)) (N:=netCost n s+1)
    (by intro i; rw [size]; exact Nat.succ_le_succ (atCost _ _))
  simp only [votes,lt,size,sumOf,smallSize,List.length_finRange,voteCost] at *
  rw [show netCost n s+1+1 = netCost n s+2 by rfl] at w
  omega

theorem dissentBound (l : Log n (codeLen n s)) (h : l.length ≤ 2*codeLen n s+1)
    (p : Slate d n (codeLen n s)) (x : Tape d n) (c : Candidate d n s) :
    size (dissent l p x c) ≤ dissentCost n s := by
  have := meetsCost l h c
  have := votesCost p x
  have := atCost c x
  simp only [dissent,conj,flip,same,size,dissentCost]
  omega

theorem pastBound (x : Tape d n) (l : Log n (codeLen n s)) (p : Panel n (codeLen n s)) :
    size (past x l p) ≤ pastCost n s l.length := by
  induction l generalizing p with
  | nil => simpa [past,pastCost] using votesCost (fun i => fixed (p i)) x
  | cons e l ih =>
    have a := votesCost (fun i => fixed (p i)) x
    have b := ih e.old
    simp only [past,pastCost,lt,eqn,size,valSize,List.length_cons,Nat.succ_mul] at *
    omega

theorem matchCost [DecidableEq I] (is r : List I) (v : I → Bool) (w : I → Pin d) :
    size (matchPins is r v w) ≤ 1 + is.length * 4 := by
  apply foldCost (N:=3)
  intro i
  split <;> simp [size,same]

end Sparse.Stack
