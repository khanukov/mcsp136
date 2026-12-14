import Proof136.HorizonGame
import Proof136.Polynomial
namespace Sparse.Horizon
open Stack Finset
variable {d n L M : ℕ}
abbrev tinyBatch (d n L : ℕ) := Fin (reps n L) → Tape d L
abbrev tinyRow (d n L : ℕ) := Tape d (seedBits n L)
abbrev tinyKeys (d n L : ℕ) := Fin (trials n L) → tinyRow d n L

def tinyUnpackBlock (ρ : Word d) (a : tinyBatch d n L) : Tuple n L := fun i => bits ρ (a i)
def tinyDecodeRow (ρ : Word d) (M : ℕ) (h : tinyRow d n L) := fromSeed n L M (bits ρ h)

def dotRow (h : tinyRow d n L) (a : tinyBatch d n L) (i : Fin (rows n L M)) :=
  sumOf (List.finRange (spanBits n L)) fun j =>
    let p : Fin L × Fin (reps n L) := finProdFinEquiv.symm j
    E.unary .indicator (conj (ref (h (Fin.castLE (fitsSeed n L M) (Toe.diag i j))))
      (ref (a p.2 p.1)))

theorem castAnd (a b : Bool) :
    ((if a && b then 1 else 0 : ℕ) : Toe.Bit) = toBit a * toBit b := by
  cases a <;> cases b <;> simp [toBit]

theorem dotSpec (ρ : Word d) (h : tinyRow d n L) (a : tinyBatch d n L) (i : Fin (rows n L M)) :
    ((ev ρ (dotRow h a i)).n : Toe.Bit) =
      imageAt (tinyDecodeRow ρ M h) (tinyUnpackBlock ρ a) i := by
  rw [dotRow,sumFin ρ _ (List.nodup_finRange _) List.mem_finRange,Nat.cast_sum]
  simp only [ev,readRef,cellBit,cellNum,conj,uop,bop,castAnd]
  rfl

def tinyCollides (M : ℕ) (h : tinyRow d n L) (a z : tinyBatch d n L) :=
  allOf (List.finRange (rows n L M)) fun i =>
    eqn (.binary .mod (dotRow h a i) (small 2)) (.binary .mod (dotRow h z i) (small 2))

theorem tinyCollideSpec (ρ : Word d) (_hm : M ≤ 2^L+1) (h : tinyRow d n L) (a z : tinyBatch d n L) :
    (ev ρ (tinyCollides M h a z)).b = true ↔
      imageAt (tinyDecodeRow ρ M h) (tinyUnpackBlock ρ a) =
        imageAt (tinyDecodeRow ρ M h) (tinyUnpackBlock ρ z) := by
  simp only [tinyCollides,allSpec,List.mem_finRange,true_implies,eqn,ev,bop,cellBit,smallSpec,
    cellNum,decide_eq_true_eq,funext_iff]
  apply forall_congr'
  intro i
  rw [← dotSpec,← dotSpec,ZMod.natCast_eq_natCast_iff]
  rfl

def tinyIdentical (a z : tinyBatch d n L) :=
  allOf (rect (reps n L) L) fun i => same (ref (a i.1 i.2)) (ref (z i.1 i.2))

theorem tinyIdenticalSpec (ρ : Word d) (a z : tinyBatch d n L) :
    (ev ρ (tinyIdentical a z)).b = true ↔ tinyUnpackBlock ρ a = tinyUnpackBlock ρ z := by
  simp only [tinyIdentical,allSpec,rectMem,true_implies,same,ev,bop,cellBit,readRef,beq_iff_eq]
  exact ⟨fun h => funext (fun i => funext (fun j => h (i,j))),
    fun h i => congrFun (congrFun h i.1) i.2⟩

def tinyFull (P : Tape d L → E d) (a : tinyBatch d n L) :=
  allOf (List.finRange _) fun i => P (a i)

def tinyGame (P : Tape d L → E d) (M : ℕ) (H : tinyKeys d n L)
    (w : Tape d L) (a : tinyBatch d n L) (z : Fin (trials n L) → tinyBatch d n L) : E d :=
  if M ≤ 1 then conj (.lit (decide (M = 1))) (Stack.flip (P w))
  else impl (tinyFull P a) (anyOf (List.finRange _) fun j =>
    impl (tinyFull P (z j)) (impl (tinyCollides M (H j) a (z j)) (tinyIdentical a (z j))))

theorem tinyGameEval (ρ : Word d) (P : Tape d L → E d) (S : Addr n → Word L → Bool)
    (x : Tape d n) (hp : ∀ c, (ev ρ (P c)).b = S (addressOf ρ x) (bits ρ c))
    (hm : M ≤ 2^L+1) (H : tinyKeys d n L)
    (w : Tape d L) (a : tinyBatch d n L) (z : Fin (trials n L) → tinyBatch d n L) :
    (ev ρ (tinyGame P M H w a z)).b =
    contest S M (fun i => tinyDecodeRow ρ M (H i))
      (addressOf ρ x,bits ρ w,tinyUnpackBlock ρ a,fun j => tinyUnpackBlock ρ (z j)) := by
  unfold tinyGame contest
  by_cases e : M ≤ 1
  · simp [e,conj,Stack.flip,ev,bop,uop,hp]
  · apply Bool.eq_iff_iff.mpr
    simp only [if_neg e,impSpec,tinyFull,allSpec,anySpec,tinyCollideSpec ρ hm,tinyIdenticalSpec,
      List.mem_finRange,true_implies,true_and,hp,decide_eq_true_eq]
    rfl


def rowPrice (n L : ℕ) := 1+spanBits n L*5
def tinyCompareCost (n L : ℕ) := 1+(spanBits n L+2)*(2*rowPrice n L+10)
def tinyEqualCost (n L : ℕ) := 1+reps n L*L*4
def tinyFullCost (n L b : ℕ) := 1+reps n L*(b+1)
def tinyGameCost (n L b : ℕ) :=
  let f := tinyFullCost n L b
  b+3 + (f + (1 + trials n L*(f + (tinyCompareCost n L + tinyEqualCost n L + 2) + 2 + 1)) + 2)


theorem dotBound (h : tinyRow d n L) (a : tinyBatch d n L) (i : Fin (rows n L M)) :
    size (dotRow h a i) ≤ rowPrice n L := by
  unfold dotRow rowPrice
  conv_rhs => rw [← show (List.finRange (spanBits n L)).length = spanBits n L from List.length_finRange]
  apply foldCost (N:=4)
  intro j
  simp [size,conj]

theorem tinyCompareBound (M : ℕ) (h : tinyRow d n L) (a z : tinyBatch d n L) :
    size (tinyCollides M h a z) ≤ tinyCompareCost n L := by
  have le : rows n L M ≤ spanBits n L + 2 := min_le_left _ _
  refine (foldCost .both (.lit true) (List.finRange (rows n L M)) _
    (N:=2*rowPrice n L+9) ?_).trans ?_
  · intro i
    have := dotBound h a i
    have := dotBound h z i
    simp only [eqn,size,smallSize]
    omega
  · simp only [tinyCompareCost,size,List.length_finRange]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem tinyIdenticalBound (a z : tinyBatch d n L) :
    size (tinyIdentical a z) ≤ tinyEqualCost n L := by
  unfold tinyIdentical tinyEqualCost
  rw [← show (rect (reps n L) L).length = reps n L*L by simp [rect]]
  apply foldCost (N:=3)
  intro i
  simp [size,same]

theorem tinyFullBound {b : ℕ} (P : Tape d L → E d) (hp : ∀ c, size (P c) ≤ b)
    (a : tinyBatch d n L) : size (tinyFull P a) ≤ tinyFullCost n L b := by
  simpa only [size,List.length_finRange] using foldCost .both (.lit true)
    (List.finRange _) (fun i => P (a i)) (fun i => hp (a i))

theorem tinyGameBound {b : ℕ} (P : Tape d L → E d) (hp : ∀ c, size (P c) ≤ b)
    (M : ℕ) (H : tinyKeys d n L) (w : Tape d L) (a : tinyBatch d n L)
    (z : Fin (trials n L) → tinyBatch d n L) :
    size (tinyGame P M H w a z) ≤ tinyGameCost n L b := by
  unfold tinyGame tinyGameCost
  split
  · have := hp w
    simp only [conj,Stack.flip,size]
    omega
  · have h := tinyFullBound P hp a
    have r := foldCost .either (.lit false) (List.finRange _)
      (fun j => impl (tinyFull P (z j)) (impl (tinyCollides M (H j) a (z j)) (tinyIdentical a (z j))))
      (N:=tinyFullCost n L b + (tinyCompareCost n L + tinyEqualCost n L + 2) + 2)
      (by
        intro j
        have := tinyFullBound P hp (z j)
        have := tinyCompareBound M (H j) a (z j)
        have := tinyIdenticalBound a (z j)
        simp only [impl,size]
        omega)
    simp only [impl,anyOf,size,List.length_finRange] at *
    omega

def tinyProofCode (p : Tape d (pWidth n L)) : Tape d L :=
  front (a:=L) (b:=seedBits n L*trials n L) p

def tinyProofKeys (p : Tape d (pWidth n L)) : tinyKeys d n L := fun i =>
  col (a:=seedBits n L) (b:=trials n L) (back (a:=L) p) i
def tinyQueryX (y : Tape d (yWidth n L)) : Tape d n :=
  front (a:=n) (b:=L+(L*reps n L+L*reps n L*trials n L)) y
def tinyQueryW (y : Tape d (yWidth n L)) : Tape d L :=
  front (a:=L) (b:=L*reps n L+L*reps n L*trials n L)
    (back (a:=n) (b:=L+(L*reps n L+L*reps n L*trials n L)) y)
def tinyBlocks (y : Tape d (yWidth n L)) : Tape d (L*reps n L+L*reps n L*trials n L) :=
  back (a:=L) (back (a:=n) (b:=L+(L*reps n L+L*reps n L*trials n L)) y)
def tinyQueryA (y : Tape d (yWidth n L)) : tinyBatch d n L :=
  col (a:=L) (b:=reps n L) (front (b:=L*reps n L*trials n L) (tinyBlocks y))
def tinyQueryZ (y : Tape d (yWidth n L)) (i : Fin (trials n L)) : tinyBatch d n L :=
  col (a:=L) (b:=reps n L) (col (b:=trials n L) (back (a:=L*reps n L) (tinyBlocks y)) i)


local infixl:65 " ⊞ " => plusPoly
local infixl:70 " ⊠ " => timesPoly
local notation "C" => constantPoly

theorem repsPoly : Poly (fun n s => reps n (codeLen n s)) := by
  have log : Poly (fun n s => lg n (codeLen n s)) := by
    obtain ⟨k,b⟩ := nPoly ⊞ codePoly ⊞ C 1
    exact ⟨k,fun n s => (Nat.succ_le_succ (Nat.log2_le_self _)).trans (b n s)⟩
  exact C 11 ⊠ (C 2 ⊠ log ⊞ C 10)
theorem spanPoly : Poly (fun n s => spanBits n (codeLen n s)) := codePoly ⊠ repsPoly
theorem trialsPoly : Poly (fun n s => trials n (codeLen n s)) := nPoly ⊞ spanPoly ⊞ C 1
theorem tinyArgPoly : Poly (fun n s => pWidth n (codeLen n s) + yWidth n (codeLen n s)) :=
  (codePoly ⊞ (spanPoly ⊞ (spanPoly ⊞ C 2)) ⊠ trialsPoly) ⊞
  (nPoly ⊞ (codePoly ⊞ (spanPoly ⊞ spanPoly ⊠ trialsPoly)))
theorem tinyGamePoly {f : ℕ → ℕ → ℕ} (h : Poly f) :
    Poly (fun n s => tinyGameCost n (codeLen n s) (f n s)) := by
  have t := C 1 ⊞ repsPoly ⊠ (h ⊞ C 1)
  have cp := C 1 ⊞ (spanPoly ⊞ C 2) ⊠ (C 2 ⊠ (C 1 ⊞ spanPoly ⊠ C 5) ⊞ C 10)
  have ep := C 1 ⊞ repsPoly ⊠ codePoly ⊠ C 4
  exact h ⊞ C 3 ⊞ (t ⊞ (C 1 ⊞ trialsPoly ⊠ (t ⊞ (cp ⊞ ep ⊞ C 2) ⊞ C 2 ⊞ C 1)) ⊞ C 2)
end Sparse.Horizon
