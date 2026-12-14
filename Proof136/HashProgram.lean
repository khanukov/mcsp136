import Proof136.PanelProgram

namespace Sparse.Stack
open Finset
variable {d n L M : ℕ}
abbrev digits (n L : ℕ) := (L+1)*copies n L+2
abbrev Batch (d n L : ℕ) := Fin (copies n L) → Tape d L
abbrev Row (d n L : ℕ) := Coord n L → Tape d (digits n L)
abbrev Keys (d n L : ℕ) := Fin (rounds n L) → Row d n L

def unpackBlock (ρ : Word d) (a : Batch d n L) : Block n L := fun i => bits ρ (a i)
def decodeRow (ρ : Word d) (M : ℕ) (h : Row d n L) :=
  fun i => residue (digits n L) (bins n L M) (bits ρ (h i))
def total (h : Row d n L) (a : Batch d n L) :=
  sumOf (rect (copies n L) L) fun i =>
    E.mux (ref (a i.1 i.2)) (val (h i)) .zero

theorem totalSpec (ρ : Word d) (h : Row d n L) (a : Batch d n L) (M : ℕ) :
    ((ev ρ (total h a)).n : ZMod (bins n L M)) =
      hashBit flat (decodeRow ρ M h) (unpackBlock ρ a) := by
  rw [total,sumFin ρ _ (rectNodup _ _) rectMem,Nat.cast_sum,hashBit]
  apply sum_congr rfl
  intro i _
  simp only [ev,readRef,cellBit,valSpec,flat,unpackBlock,bits,decodeRow,residue]
  split <;> simp [bits]

def collides (M : ℕ) (h : Row d n L) (a z : Batch d n L) :=
  let m := literal (digits n L+1) (bins n L M)
  eqn (.binary .mod (total h a) m) (.binary .mod (total h z) m)

theorem collideSpec (ρ : Word d) (hm : M ≤ 2^L+1) (h : Row d n L) (a z : Batch d n L) :
    (ev ρ (collides M h a z)).b = true ↔
      hashBit flat (decodeRow ρ M h) (unpackBlock ρ a) =
        hashBit flat (decodeRow ρ M h) (unpackBlock ρ z) := by
  have hb : bins n L M < 2^(digits n L+1) := by
    rw [pow_succ]
    have e : bins n L M ≤ 2^digits n L := seedWidth _ hm
    have := Nat.two_pow_pos (digits n L)
    omega
  rw [← totalSpec,← totalSpec,ZMod.natCast_eq_natCast_iff]
  simp only [collides,eqn,ev,bop,literalSpec ρ _ hb,cellBit,cellNum,decide_eq_true_eq]
  rfl

def identical (a z : Batch d n L) :=
  allOf (rect (copies n L) L) fun i => same (ref (a i.1 i.2)) (ref (z i.1 i.2))

theorem identicalSpec (ρ : Word d) (a z : Batch d n L) :
    (ev ρ (identical a z)).b = true ↔ unpackBlock ρ a = unpackBlock ρ z := by
  simp only [identical,allSpec,rectMem,true_implies,same,ev,bop,cellBit,readRef,beq_iff_eq]
  exact ⟨fun h => funext (fun i => funext (fun j => h (i,j))),
    fun h i => congrFun (congrFun h i.1) i.2⟩

def full (P : Tape d L → E d) (a : Batch d n L) :=
  allOf (List.finRange _) fun i => P (a i)

def game (P : Tape d L → E d) (M : ℕ) (H : Keys d n L)
    (w : Tape d L) (a : Batch d n L) (z : Fin (rounds n L) → Batch d n L) : E d :=
  if M ≤ 1 then conj (.lit (decide (M = 1))) (flip (P w))
  else impl (full P a) (anyOf (List.finRange _) fun j =>
    impl (full P (z j)) (impl (collides M (H j) a (z j)) (identical a (z j))))

theorem gameEval (ρ : Word d) (P : Tape d L → E d) (S : Addr n → Word L → Bool)
    (x : Tape d n) (hp : ∀ c, (ev ρ (P c)).b = S (addressOf ρ x) (bits ρ c))
    (hm : M ≤ 2^L+1) (H : Keys d n L)
    (w : Tape d L) (a : Batch d n L) (z : Fin (rounds n L) → Batch d n L) :
    (ev ρ (game P M H w a z)).b =
    challenge S M (fun i => decodeRow ρ M (H i))
      (addressOf ρ x,bits ρ w,unpackBlock ρ a,fun j => unpackBlock ρ (z j)) := by
  unfold game challenge
  by_cases e : M ≤ 1
  · simp [e,conj,flip,ev,bop,uop,hp]
  · apply Bool.eq_iff_iff.mpr
    simp only [if_neg e,impSpec,full,allSpec,anySpec,collideSpec ρ hm,identicalSpec,
      List.mem_finRange,true_implies,true_and,hp,decide_eq_true_eq]
    rfl

def totalCost (n L : ℕ) := 1+copies n L*L*(2*digits n L+6)
def compareCost (n L : ℕ) :=
  2*(totalCost n L+(2*(digits n L+1)+2)+1)+1
def equalCost (n L : ℕ) := 1+copies n L*L*4
def fullCost (n L b : ℕ) := 1+copies n L*(b+1)
def gameCost (n L b : ℕ) :=
  let f := fullCost n L b
  b+3 + (f + (1 + rounds n L*(f + (compareCost n L + equalCost n L + 2) + 2 + 1)) + 2)

theorem totalBound (h : Row d n L) (a : Batch d n L) :
    size (total h a) ≤ totalCost n L := by
  unfold total totalCost
  rw [← show (rect (copies n L) L).length = copies n L*L by simp [rect]]
  apply foldCost (N:=2*digits n L+5)
  intro i
  simp only [size,refSize,valSize]
  omega

theorem compareBound (M : ℕ) (h : Row d n L) (a z : Batch d n L) :
    size (collides M h a z) ≤ compareCost n L := by
  have := totalBound h a
  have := totalBound h z
  simp only [collides,eqn,literal,size,valSize,compareCost]
  omega

theorem identicalBound (a z : Batch d n L) :
    size (identical a z) ≤ equalCost n L := by
  unfold identical equalCost
  rw [← show (rect (copies n L) L).length = copies n L*L by simp [rect]]
  apply foldCost (N:=3)
  intro i
  simp [size,same]

theorem fullBound {b : ℕ} (P : Tape d L → E d) (hp : ∀ c, size (P c) ≤ b)
    (a : Batch d n L) : size (full P a) ≤ fullCost n L b := by
  simpa only [size,List.length_finRange] using foldCost .both (.lit true)
    (List.finRange _) (fun i => P (a i)) (fun i => hp (a i))

theorem gameBound {b : ℕ} (P : Tape d L → E d) (hp : ∀ c, size (P c) ≤ b)
    (M : ℕ) (H : Keys d n L) (w : Tape d L) (a : Batch d n L)
    (z : Fin (rounds n L) → Batch d n L) :
    size (game P M H w a z) ≤ gameCost n L b := by
  unfold game gameCost
  split
  · have := hp w
    simp only [conj,flip,size]
    omega
  · have h := fullBound P hp a
    have r := foldCost .either (.lit false) (List.finRange _)
      (fun j => impl (full P (z j)) (impl (collides M (H j) a (z j)) (identical a (z j))))
      (N:=fullCost n L b + (compareCost n L + equalCost n L + 2) + 2)
      (by
        intro j
        have := fullBound P hp (z j)
        have := compareBound M (H j) a (z j)
        have := identicalBound a (z j)
        simp only [impl,size]
        omega)
    simp only [impl,anyOf,size,List.length_finRange] at *
    omega
end Sparse.Stack
