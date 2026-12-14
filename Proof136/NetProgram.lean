import Proof136.Terms
import Proof136.Circuit
import Proof136.FiniteControl

namespace Sparse.Stack
variable {d n s : ℕ}
abbrev Candidate (d n s : ℕ) := Tape d (codeLen n s)

def loc (x : Addr n) : Tape d n := fixed ((Tableau.wordIndex n).symm x)
def addressOf (ρ : Word d) (x : Tape d n) := addrD n (bits ρ x)
@[simp] theorem addressLoc (ρ : Word d) (x : Addr n) : addressOf ρ (loc x) = x :=
  (Tableau.wordIndex n).apply_symm_apply x

def field (c : Candidate d n s) (i : Fin (slots s)) :=
  val (fun j : Fin (width n s) => c (finProdFinEquiv (i,j)))
theorem fieldSpec (ρ : Word d) (c : Candidate d n s) (i : Fin (slots s)) :
    ev ρ (field c i) = .num (parse n s (bits ρ c) i) := by
  rw [field,valSpec]; rfl

def cnt (c : Candidate d n s) := field c ⟨0,by unfold slots; omega⟩
def out (c : Candidate d n s) := field c ⟨1,by unfold slots; omega⟩
def kind (c : Candidate d n s) (i : Fin s) := field c ⟨3*i.val+2,by unfold slots; omega⟩
def left (c : Candidate d n s) (i : Fin s) := field c ⟨3*i.val+3,by unfold slots; omega⟩
def right (c : Candidate d n s) (i : Fin s) := field c ⟨3*i.val+4,by unfold slots; omega⟩

def conj (a b : E d) := E.binary .both a b
def impl (a b : E d) := E.binary .either (.unary .neg a) b
def lt (a b : E d) := E.binary .smaller a b
def eqn (a b : E d) := E.binary .equal a b

theorem andSpec (ρ : Word d) (a b : E d) :
    (ev ρ (conj a b)).b = true ↔ (ev ρ a).b = true ∧ (ev ρ b).b = true := by
  simp [conj,ev,bop]
theorem impSpec (ρ : Word d) (a b : E d) :
    (ev ρ (impl a b)).b = true ↔ ((ev ρ a).b = true → (ev ρ b).b = true) := by
  simp [impl,ev,bop,uop]
  cases (ev ρ a).b <;> simp

def gateCheck (c : Candidate d n s) (i : Fin s) : E d :=
  let lim := small (n+2+i.val)
  let is0 := eqn (right c i) .zero
  .mux (lt (small i.val) (cnt c))
    (conj (lt (kind c i) (small 3)) (conj (lt (left c i) lim)
      (conj (lt (right c i) lim) (impl (eqn (kind c i) (small 2)) is0))))
    (conj (eqn (kind c i) .zero) (conj (eqn (left c i) .zero) is0))

def check (c : Candidate d n s) :=
  conj (allOf (List.finRange _) (fun i => lt (field c i) (small (n+s+2+1))))
    (conj (lt (cnt c) (small (s+1)))
     (conj (lt (out c) (.binary .add (small (n+2)) (cnt c)))
       (allOf (List.finRange _) (gateCheck c))))

theorem gateSpec (ρ : Word d) (c : Candidate d n s) (i : Fin s) :
    let g := parse n s (bits ρ c)
    (ev ρ (gateCheck c i)).b = true ↔
    if i.val < gates g then
      tag g i < 3 ∧ lhs g i < n+2+i.val ∧ rhs g i < n+2+i.val ∧ (tag g i = 2 → rhs g i = 0)
    else tag g i = 0 ∧ lhs g i = 0 ∧ rhs g i = 0 := by
  dsimp only
  simp only [gateCheck,ev,lt,cnt,fieldSpec,smallSpec,bop,cellNum,cellBit,decide_eq_true_eq,gates]
  split <;> simp [andSpec,impSpec,eqn,lt,kind,left,right,ev,fieldSpec,smallSpec,bop,tag,lhs,rhs]

theorem checkSpec (ρ : Word d) (c : Candidate d n s) :
    (ev ρ (check c)).b = (circuits n s).valid (bits ρ c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,andSpec,allSpec,List.mem_finRange,true_implies,gateSpec,
    lt,cnt,out,ev,fieldSpec,smallSpec,bop,cellBit,cellNum,decide_eq_true_eq,Nat.lt_succ_iff,
    circuits,legal,gates,output]

def net (c : Candidate d n s) (x : Tape d n) : ℕ → E d
  | 0 => .binary .cons (.lit false) (.binary .cons (.lit true) (vec x))
  | k+1 =>
    if h : k < s then
      let i : Fin s := ⟨k,h⟩
      .gate (net c x k) (lt (small k) (cnt c)) (kind c i) (left c i) (right c i)
    else net c x k

def atAddr (c : Candidate d n s) (x : Tape d n) : E d :=
  .binary .read (net c x s) (out c)

theorem netSpec (ρ : Word d) (c : Candidate d n s) (x : Tape d n) (k : ℕ) :
    ev ρ (net c x k) = .vec (wires (parse n s (bits ρ c)) (addressOf ρ x) k) := by
  induction k with
  | zero =>
    have h : (fun j : Fin n => (addressOf ρ x).val.testBit j.val) = bits ρ x :=
      (Tableau.wordIndex n).symm_apply_apply _
    simp [net,ev,bop,vecSpec,wires,h]
  | succ k ih =>
    rw [net,wires]
    split
    · simp only [ev,ih,lt,cnt,kind,left,right,fieldSpec,smallSpec,bop,extend,
        cellBit,cellNum,cellVec,decide_eq_true_eq,gates,tag,lhs,rhs]
    · exact ih

theorem atSpec (ρ : Word d) (c : Candidate d n s) (x : Tape d n) :
    (ev ρ (atAddr c x)).b = (circuits n s).eval (bits ρ c) (addressOf ρ x) := by
  rw [atAddr,ev,netSpec,out,fieldSpec]; rfl

def unitCost (n s : ℕ) := 100*(n+s+width n s+1)
def netCost (n s : ℕ) := (slots s+s+4)*unitCost n s

theorem gateCost (c : Candidate d n s) (i : Fin s) :
    size (gateCheck c i) + 1 ≤ unitCost n s := by
  simp only [gateCheck,lt,eqn,conj,impl,cnt,kind,left,right,field,size,valSize,smallSize,unitCost]
  omega

theorem checkCost (c : Candidate d n s) : size (check c) ≤ netCost n s := by
  have a := foldCost .both (.lit true) (List.finRange (slots s))
    (fun i => lt (field c i) (small (n+s+2+1))) (N:=unitCost n s - 1)
    (by intro i; simp only [lt,size,field,valSize,smallSize,unitCost]; omega)
  have b := foldCost .both (.lit true) (List.finRange s) (gateCheck c)
    (N:=unitCost n s - 1) (by intro i; have := gateCost c i; omega)
  have pos : 1 ≤ unitCost n s := by unfold unitCost; omega
  simp only [List.length_finRange,Nat.sub_add_cancel pos,size] at a b
  unfold check conj allOf
  simp only [size]
  unfold netCost
  rw [Nat.add_mul,Nat.add_mul]
  simp only [lt,out,cnt,size,field,smallSize,valSize,unitCost] at *
  omega

theorem netSize (c : Candidate d n s) (x : Tape d n) (k : ℕ) :
    size (net c x k) ≤ (k+1)*unitCost n s := by
  induction k with
  | zero => simp [net,size,unitCost]; omega
  | succ k ih =>
    rw [net,Nat.succ_mul (k+1)]
    split
    · simp only [size,cnt,kind,left,right,field,lt,smallSize,valSize,unitCost] at *
      omega
    · omega

theorem atCost (c : Candidate d n s) (x : Tape d n) :
    size (atAddr c x) ≤ netCost n s := by
  have h := netSize c x s
  simp only [atAddr,size,out,field,valSize,netCost,Nat.add_mul,Nat.one_mul] at *
  unfold unitCost at *
  omega

end Sparse.Stack
