import Proof136.Format135

namespace Sparse.Format135
variable {n s : ℕ}

def suffix (w : ℕ) (f : Bits) (i : ℕ) := f.drop (i*(2+2*w))
def opAt (w : ℕ) (f : Bits) (i : ℕ) := number ((suffix w f i).take 2)
def aAt (w : ℕ) (f : Bits) (i : ℕ) := number (((suffix w f i).drop 2).take w)
def bAt (w : ℕ) (f : Bits) (i : ℕ) := number (((suffix w f i).drop (2+w)).take w)

theorem slotsNext (w out : ℕ) (f v : Bits) (i k : ℕ) :
    slots w out (suffix w f i) v (k+1) =
      (gateValue (opAt w f i) (aAt w f i) (bAt w f i) v >>= fun b =>
        slots w out (suffix w f (i+1)) (v ++ [b]) k) := by
  simp only [slots,opAt,aAt,bAt,suffix,List.drop_drop,Nat.succ_mul]

theorem slotConditions (n w out : ℕ) (f v : Bits) (i k : ℕ)
    (len : v.length = n+2+i) (ok : (slots w out (suffix w f i) v k).isSome = true) :
    zeros (suffix w f (i+k)) = true ∧ out < n+2+(i+k) ∧
    ∀ j, i ≤ j → j < i+k → GoodGate (n+2+j) (opAt w f j) (aAt w f j) (bAt w f j) := by
  induction k generalizing v i with
  | zero =>
    rw [slots] at ok
    split at ok
    · rename_i hz
      have le : out < v.length := by
        by_contra! bad
        rw [List.getElem?_eq_none bad] at ok
        contradiction
      exact ⟨hz,by omega,fun _ _ _ => by omega⟩
    · contradiction
  | succ k ih =>
    rw [slotsNext] at ok
    cases e : gateValue (opAt w f i) (aAt w f i) (bAt w f i) v with
    | none => rw [e] at ok; contradiction
    | some b =>
      have good := valueGood v (opAt w f i) (aAt w f i) (bAt w f i) (by rw [e]; rfl)
      rw [e] at ok
      have rest := ih (v++[b]) (i+1) (by simp [len,Nat.add_assoc]) ok
      rw [show i+1+k=i+(k+1) by omega] at rest
      refine ⟨rest.1,rest.2.1,fun j ge lt => ?_⟩
      rcases ge.eq_or_lt with rfl|le
      · rw [← len]; exact good
      · exact rest.2.2 _ le lt

def readNet (s w k out : ℕ) (f : Bits) : Net s := fun j =>
  if j.val = 0 then k else if j.val = 1 then out else
  let i := (j.val-2)/3
  if i < k then
    if (j.val-2)%3 = 0 then opAt w f i
    else if (j.val-2)%3 = 1 then aAt w f i else bAt w f i
  else 0

@[simp] theorem countRead (s w k out : ℕ) (f : Bits) : gates (readNet s w k out f) = k := rfl
@[simp] theorem outputRead (s w k out : ℕ) (f : Bits) : output (readNet s w k out f) = out := rfl

@[simp] theorem tagRead (w k out : ℕ) (f : Bits) (i : Fin s) :
    tag (readNet s w k out f) i = if i.val < k then opAt w f i.val else 0 := by
  simp only [tag,readNet,show 3*i.val+2 ≠ 0 by omega,show 3*i.val+2 ≠ 1 by omega,
    if_false,show (3*i.val+2-2)/3 = i.val by omega,show (3*i.val+2-2)%3 = 0 by omega,if_true]

@[simp] theorem lhsRead (w k out : ℕ) (f : Bits) (i : Fin s) :
    lhs (readNet s w k out f) i = if i.val < k then aAt w f i.val else 0 := by
  simp only [lhs,readNet,show 3*i.val+3 ≠ 0 by omega,show 3*i.val+3 ≠ 1 by omega,
    if_false,show (3*i.val+3-2)/3 = i.val by omega,show (3*i.val+3-2)%3 = 1 by omega,
    Nat.one_ne_zero,if_true]

@[simp] theorem rhsRead (w k out : ℕ) (f : Bits) (i : Fin s) :
    rhs (readNet s w k out f) i = if i.val < k then bAt w f i.val else 0 := by
  simp only [rhs,readNet,show 3*i.val+4 ≠ 0 by omega,show 3*i.val+4 ≠ 1 by omega,
    if_false,show (3*i.val+4-2)/3 = i.val by omega,show (3*i.val+4-2)%3 = 2 by omega,
    show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide]

theorem readLegal (w k out : ℕ) (f : Bits) (le : k ≤ s) (lt : out < n+2+k)
    (g : ∀ i < k, GoodGate (n+2+i) (opAt w f i) (aAt w f i) (bAt w f i)) :
    legal n (readNet s w k out f) = true := by
  rw [legal,decide_eq_true_eq,countRead,outputRead]
  refine ⟨?_,le,lt,?_⟩
  · intro j
    unfold readNet
    split
    · omega
    split
    · omega
    simp only
    split
    · rename_i h
      have e := g _ h
      unfold GoodGate at e
      split_ifs <;> omega
    · omega
  · intro i
    simp only [tagRead,lhsRead,rhsRead]
    split
    · rename_i h
      exact g _ h
    · exact ⟨rfl,rfl,rfl⟩
theorem readSemantics (w k out : ℕ) (f : Bits) (x : Addr n)
    (hg : legal n (readNet s w k out f) = true) (hz : zeros (suffix w f k) = true)
    (i r : ℕ) (eq : i+r = k) :
    let g := readNet s w k out f
    slots w out (suffix w f i) (wires g x i) r = some (computes g x) := by
  let g := readNet s w k out f
  have le : k ≤ s := (of_decide_eq_true hg).2.1
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    have h : out < (wires g x k).length := by
      rw [wireCount _ _ _ le,show gates g = k from rfl,min_self]
      exact (of_decide_eq_true hg).2.2.1
    dsimp only
    rw [slots,if_pos hz,computes,inactive g x s le]
    exact readAt _ _ h
  | succ r ih =>
    have lo : i < k := by omega
    let j : Fin s := ⟨i,lo.trans_le le⟩
    have a := stepValue g hg x j lo
    have next := goodValue _ _ _ _ a.1
    have now := a.2
    simp only [g,tagRead,lhsRead,rhsRead,if_pos lo,j] at next now
    dsimp only
    rw [slotsNext,next,Option.bind_eq_bind,Option.some_bind,← now]
    exact ih (i+1) (by omega)

theorem compileBack (c : Bits) (ok : valid n s c = true) :
    ∃ g : Net s, legal n g = true ∧ ∀ x : Addr n, parse n s c x.val = some (computes g x) := by
  let w := width n s
  let k := number (c.take w)
  let out := number ((c.drop w).take w)
  let f := c.drop (2*w)
  unfold valid parse at ok
  simp only at ok
  split at ok
  · rename_i h
    have le : k ≤ s := h.2
    have v := slotConditions n w out f ([false,true] ++ (List.range n).map (0:ℕ).testBit)
      0 k (by simp) (by simpa only [suffix,Nat.zero_mul,List.drop_zero] using ok)
    rw [Nat.zero_add] at v
    have hg := readLegal w k out f le v.2.1 (fun i hi => v.2.2 i (Nat.zero_le _) hi)
    refine ⟨_,hg,fun x => ?_⟩
    rw [parse]
    simp only [if_pos h]
    rw [inputs (readNet s w k out f) x]
    simpa only [suffix,Nat.zero_mul,List.drop_zero] using readSemantics w k out f x hg v.1 0 k
      (Nat.zero_add _)
  · contradiction

def Realizes (s : ℕ) (tab : Table n) (c : Bits) :=
  valid n s c = true ∧ ∀ x : Addr n, circuit n s c x.val = tab x

def Correct135 (s : ℕ) (tab : Table n) : Option Bits → Prop
  | none => ¬ ∃ c, Realizes s tab c
  | some c => c.length = size n s ∧ Realizes s tab c

theorem forward (g : Net s) (h : legal n g = true) (tab : Table n)
    (e : ∀ x, computes g x = tab x) : Correct135 s tab (some (serialize n g)) := by
  have ok := encodedValue g h (⟨0,Nat.two_pow_pos _⟩ : Addr n)
  refine ⟨encodedLength _ h,?_,fun x => ?_⟩
  · unfold valid
    rw [show parse n s (serialize n g) 0 = _ from ok]; rfl
  · rw [circuit,encodedValue g h x,e]; rfl

theorem backward (c : Bits) (tab : Table n) (h : Realizes s tab c) :
    ∃ g : Net s, legal n g = true ∧ ∀ x, computes g x = tab x := by
  obtain ⟨g,a,b⟩ := compileBack c h.1
  refine ⟨g,a,fun x => ?_⟩
  have e := h.2 x
  rw [circuit,b] at e
  exact e

def exportCode (n s : ℕ) (w : Word (codeLen n s)) := serialize n (Sparse.parse n s w)

def run135 (n s : ℕ) (O : Horizon.Language) (xs : Bits) :=
  (Horizon.execute n s O xs).map fun r => (r.1.map (exportCode n s),r.2)
end Sparse.Format135
