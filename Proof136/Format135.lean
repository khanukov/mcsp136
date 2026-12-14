import Proof136.OnePass

namespace Sparse.Format135

/- MCSP-135 cfea631fa8d1915dbd66a4690eb8c3dd9789b9af.
   Parser from MCSP/Proof.lean, 269–302. Field codec from MCSP/Codec.lean,
   118–138 and MCSP/Serialize.lean, 5–24. Local namespace only. -/
abbrev Bits := List Bool
def number (bs : Bits) := bs.foldl (fun x b => 2*x + b.toNat) 0
def zeros (bs : Bits) := bs.all (!·)
def gateValue (op a b : Nat) (wires : Bits) : Option Bool := do
  let x ← wires[a]?
  match op with
  | 0 => return x && (← wires[b]?)
  | 1 => return x || (← wires[b]?)
  | 2 => if b = 0 then return !x else none
  | _ => none

def slots (w : Nat) (out : Nat) (fields wires : Bits) : Nat → Option Bool
  | 0 => if zeros fields then wires[out]? else none
  | k+1 => do
    let op := number (fields.take 2)
    let a := number ((fields.drop 2).take w)
    let b := number ((fields.drop (2+w)).take w)
    let x ← gateValue op a b wires
    slots w out (fields.drop (2+2*w)) (wires ++ [x]) k

def width (n s : Nat) := Nat.log2 (n+s+1) + 1
def size (n s : Nat) := 2 * width n s + s * (2+2*width n s)

def parse (n s : Nat) (code : Bits) (i : Nat) : Option Bool :=
  let w := width n s
  let g := number (code.take w)
  let out := number ((code.drop w).take w)
  if code.length = size n s ∧ g ≤ s then
    slots w out (code.drop (2*w)) ([false,true] ++ (List.range n).map i.testBit) g
  else none

def valid (n s : Nat) (code : Bits) := (parse n s code 0).isSome
def circuit (n s : Nat) (code : Bits) (i : Nat) := (parse n s code i).getD false

def encodeNat : Nat → Nat → Bits
  | 0,_ => []
  | d+1,i => decide (i%2=1) :: encodeNat d (i/2)

def decodeNat : Bits → Nat
  | [] => 0
  | b::bs => b.toNat + 2*decodeNat bs

theorem natWidth (d i : Nat) : (encodeNat d i).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [encodeNat,ih]

theorem natRound (d i : Nat) (le : i < 2^d) : decodeNat (encodeNat d i) = i := by
  induction d generalizing i with
  | zero => rw [Nat.pow_zero] at le; exact (show 0 = i by omega)
  | succ d ih =>
    rw [Nat.pow_succ] at le
    rw [encodeNat,decodeNat,ih _ (by omega)]
    by_cases h : i%2 = 1 <;> simp [h] <;> omega

def field (w i : Nat) := (encodeNat w i).reverse

theorem reversed (x : Bits) : number x.reverse = decodeNat x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,decodeNat,← ih]
    simp only [number,List.foldl_append,List.foldl_cons,List.foldl_nil]
    omega

theorem fieldRead (w i : Nat) (h : i < 2^w) (tail : Bits) :
    number ((field w i ++ tail).take w) = i ∧
      (field w i ++ tail).drop w = tail := by
  have l : (field w i).length = w := by simp [field,natWidth]
  have a := List.take_left (l₁ := field w i) (l₂ := tail)
  have b := List.drop_left (l₁ := field w i) (l₂ := tail)
  rw [l] at a b
  rw [a]
  exact ⟨(reversed _).trans (natRound _ _ h),b⟩


variable {n s : ℕ}

theorem widthRatio (n s : ℕ) : Sparse.width n s ≤ width n s + 1 := by
  have h := @Nat.lt_log2_self (n+s+1)
  have e := @Nat.log2_self_le (n+s+2) (by omega)
  unfold Sparse.width width
  by_contra! ge
  have m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show (n+s+1).log2+1+1 ≤ (n+s+2).log2 by omega)
  rw [pow_succ _ ((n+s+1).log2+1)] at m
  omega

theorem lengthRatio (n s : ℕ) : codeLen n s ≤ 2 * size n s := by
  have a := widthRatio n s
  have b : 1 ≤ width n s := Nat.succ_pos _
  have k := Nat.mul_le_mul_left s a
  unfold codeLen Sparse.slots size
  nlinarith

theorem queryLimit (n s : ℕ) : Horizon.total n (codeLen n s) ≤ 56 * (size n s)^2 := by
  have h := Nat.pow_le_pow_left (lengthRatio n s) 2
  apply (Horizon.quadratic _ _ (Horizon.minCode n s)).trans
  nlinarith

def GoodGate (m op a b : ℕ) := op < 3 ∧ a < m ∧ b < m ∧ (op = 2 → b = 0)

def resultBit (v : Bits) (op a b : ℕ) :=
  if op = 0 then v.getD a false && v.getD b false
  else if op = 1 then v.getD a false || v.getD b false
  else !(v.getD a false)

theorem readAt (v : Bits) (a : ℕ) (h : a < v.length) : v[a]? = some (v.getD a false) := by
  simp [List.getD,List.getElem?_eq_getElem h]

theorem goodValue (v : Bits) (op a b : ℕ) (h : GoodGate v.length op a b) :
    gateValue op a b v = some (resultBit v op a b) := by
  obtain ⟨l,hx,hy,u⟩ := h
  have x := readAt _ _ hx
  have y := readAt _ _ hy
  rcases show op = 0 ∨ op = 1 ∨ op = 2 by omega with rfl|rfl|rfl
  · rw [gateValue,x]; simp only [Option.bind_eq_bind,Option.bind_some]
    rw [y]; rfl
  · rw [gateValue,x]; simp only [Option.bind_eq_bind,Option.bind_some]
    rw [y]; rfl
  · rw [gateValue,x,u rfl]; rfl

theorem stepValue (g : Net s) (hg : legal n g = true) (x : Addr n) (i : Fin s)
    (hi : i.val < gates g) :
    GoodGate (wires g x i.val).length (tag g i) (lhs g i) (rhs g i) ∧
    wires g x (i.val+1) = wires g x i.val ++
      [resultBit (wires g x i.val) (tag g i) (lhs g i) (rhs g i)] := by
  have ok := (of_decide_eq_true hg).2.2.2 i
  rw [if_pos hi] at ok
  refine ⟨?_,?_⟩
  · rw [wireCount _ _ _ i.isLt.le,min_eq_left hi.le]
    exact ok
  · rw [wires,dif_pos i.isLt,if_pos hi]; rfl

def line (w op a b : ℕ) := field 2 op ++ (field w a ++ field w b)
def body (n : ℕ) (g : Net s) : ℕ → Bits
  | 0 => []
  | k+1 => if h : k < s then
      let i : Fin s := ⟨k,h⟩
      body n g k ++ line (width n s) (tag g i) (lhs g i) (rhs g i)
    else body n g k

theorem bodySize (g : Net s) (k : ℕ) (le : k ≤ s) :
    (body n g k).length = k * (2+2*width n s) := by
  induction k with
  | zero => simp [body]
  | succ k ih =>
    simp only [body,dif_pos (show k < s from le),List.length_append,
      ih (Nat.le_of_succ_le le),line,field,List.length_reverse,natWidth,Nat.succ_mul]
    omega

theorem bodyRead (g : Net s) (hg : legal n g = true) (x : Addr n) (k : ℕ) (le : k ≤ gates g)
    (tail : Bits) (r : ℕ) :
    slots (width n s) (output g) (body n g k ++ tail) (wires g x 0) (k+r) =
    slots (width n s) (output g) tail (wires g x k) r := by
  have lg := (of_decide_eq_true hg).2.1
  induction k generalizing tail r with
  | zero => simp [body]
  | succ k ih =>
    have lt : k < s := by omega
    let i : Fin s := ⟨k,lt⟩
    let w := width n s
    let op := tag g i
    let a := lhs g i
    let b := rhs g i
    have old := stepValue g hg x i le
    have l : (wires g x k).length = n+2+k := by
      rw [wireCount _ _ _ lt.le,min_eq_left (Nat.le_of_succ_le le)]
    have good : GoodGate (n+2+k) op a b := l ▸ old.1
    have room : n+s+1 < 2^w := Nat.lt_log2_self
    unfold GoodGate at good
    obtain ⟨o1,o2⟩ := fieldRead 2 op (by omega) (field w a ++ (field w b ++ tail))
    obtain ⟨a1,a2⟩ := fieldRead w a (by omega) (field w b ++ tail)
    obtain ⟨b1,b2⟩ := fieldRead w b (by omega) tail
    have h := goodValue _ _ _ _ old.1
    rw [body,dif_pos lt,List.append_assoc,Nat.succ_add,← Nat.add_succ,
      ih (Nat.le_of_succ_le le)]
    change slots w _ (line w op a b ++ tail) _ (r+1) = _
    rw [line,List.append_assoc,List.append_assoc,slots,o1,o2,a1,
      show 2+2*w = 2+w+w by omega,← List.drop_drop,← List.drop_drop,o2,a2,b1,
      ← List.drop_drop,o2,a2,b2]
    change (gateValue (tag g i) (lhs g i) (rhs g i) (wires g x k) >>= _) = _
    rw [h]
    exact congrArg (fun v => slots w (output g) tail v r) old.2.symm
theorem inputs (g : Net s) (x : Addr n) :
    [false,true] ++ (List.range n).map x.val.testBit = wires g x 0 := by
  rw [wires]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem inactive (g : Net s) (x : Addr n) (k : ℕ) (h : gates g ≤ k) :
    wires g x k = wires g x (gates g) := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    rw [wires]
    split
    · rw [if_neg (not_lt.mpr le)]
      exact ih
    · exact ih

def serialize (n : ℕ) (g : Net s) :=
  let w := width n s
  field w (gates g) ++ (field w (output g) ++ (body n g (gates g) ++
    List.replicate ((s-gates g)*(2+2*w)) false))

theorem encodedLength (g : Net s) (h : legal n g = true) :
    (serialize n g).length = size n s := by
  have le := (of_decide_eq_true h).2.1
  simp only [serialize,List.length_append,field,List.length_reverse,natWidth,
    bodySize g _ le,List.length_replicate,size]
  rw [← Nat.add_mul,Nat.add_sub_of_le le]; omega

theorem encodedValue (g : Net s) (hg : legal n g = true) (x : Addr n) :
    parse n s (serialize n g) x.val = some (computes g x) := by
  have sizeOK := encodedLength g hg
  have le := (of_decide_eq_true hg).2.1
  have out := (of_decide_eq_true hg).2.2.1
  let w := width n s
  let pad := List.replicate ((s-gates g)*(2+2*w)) false
  have room : n+s+1 < 2^w := Nat.lt_log2_self
  have h1 := fieldRead w (gates g) (by omega)
    (field w (output g) ++ (body n g (gates g) ++ pad))
  have h2 := fieldRead w (output g) (by omega) (body n g (gates g) ++ pad)
  have read := bodyRead g hg x (gates g) le_rfl pad 0
  rw [Nat.add_zero] at read
  have len := wireCount g x (gates g) le
  rw [min_self] at len
  have hz : zeros pad = true := by simp [zeros,pad,List.all_replicate]
  rw [parse]
  simp only [sizeOK,true_and]
  let c := field w (gates g) ++ (field w (output g) ++ (body n g (gates g) ++ pad))
  change (if number (c.take w) ≤ s then slots w (number ((c.drop w).take w)) (c.drop (2*w))
    ([false,true] ++ (List.range n).map x.val.testBit) (number (c.take w)) else none) = _
  unfold c
  rw [h1.1,if_pos le,h1.2,h2.1,show 2*w = w+w by omega,← List.drop_drop,h1.2,h2.2,
    inputs g x,read,slots,if_pos hz,computes,inactive g x s le]
  exact readAt _ _ (by omega)

theorem valueGood (v : Bits) (op a b : ℕ) (e : (gateValue op a b v).isSome = true) :
    GoodGate v.length op a b := by
  have atA : a < v.length := by
    by_contra! bad
    rw [gateValue,List.getElem?_eq_none bad] at e
    contradiction
  rw [gateValue,readAt _ _ atA] at e
  match op with
  | 0 =>
    have atB : b < v.length := by
      by_contra! bad
      simp [List.getElem?_eq_none bad] at e
    exact ⟨by decide,atA,atB,by simp⟩
  | 1 =>
    have atB : b < v.length := by
      by_contra! bad
      simp [List.getElem?_eq_none bad] at e
    exact ⟨by decide,atA,atB,by simp⟩
  | 2 =>
    have zero : b = 0 := by by_contra h; simp [h] at e
    exact ⟨by decide,atA,by omega,by simp [zero]⟩
  | _+3 => simp at e
end Sparse.Format135
