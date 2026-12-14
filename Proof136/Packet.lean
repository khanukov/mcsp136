import Proof136.Binary

namespace Sparse
/- Fixed-width wire format. Pair components occupy consecutive fields. -/
structure Codec (A : Type) (k : ℕ) where
  put : A → Word k
  get : Word k → A

variable {A B : Type} {a b : ℕ}
def Codec.pair (u : Codec A a) (v : Codec B b) : Codec (A × B) (a+b) :=
  ⟨fun x => Fin.append (u.put x.1) (v.put x.2),pairD u.get v.get⟩
@[simp] theorem pairGet (u : Codec A a) (v : Codec B b) (x : A × B) :
    (u.pair v).get ((u.pair v).put x) = (u.get (u.put x.1), v.get (v.put x.2)) := by
  simp [Codec.pair,pairD,Fin.append_left,Fin.append_right]

def wire (k : ℕ) : Codec (Word k) k := ⟨id,id⟩
def one : Codec Bool 1 := ⟨fun b _ => b,fun w => w 0⟩
def natC (k : ℕ) : Codec ℕ k := ⟨fun x i => x.testBit i.val, number⟩
def address (n : ℕ) : Codec (Addr n) n :=
  ⟨fun x => (natC n).put x.val,addrD n⟩
@[simp] theorem addressGet (n : ℕ) (x : Addr n) :
    (address n).get ((address n).put x) = x := Fin.ext (number_bits _ x.isLt)

def panelC (n L : ℕ) : Codec (Panel n L) (K n*L) :=
  ⟨fun p i => p (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
   fun w => unpack (panelD n L w)⟩
@[simp] theorem panelGet (n L : ℕ) (p : Panel n L) :
    (panelC n L).get ((panelC n L).put p) = p := by
  funext i j
  simp only [panelC,unpack,panelD,Equiv.symm_apply_apply]

def eventC (n L : ℕ) : Codec (Event n L) (n+(1+K n*L)) :=
  let u := (address n).pair (one.pair (panelC n L))
  ⟨fun e => u.put (e.x,e.label,e.old),fun w =>
    let v := u.get w
    ⟨v.1,v.2.1,v.2.2⟩⟩
@[simp] theorem eventGet (n L : ℕ) (e : Event n L) :
    (eventC n L).get ((eventC n L).put e) = e := by
  simp only [eventC,pairGet,panelGet,addressGet]; rfl

def histWidth (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (1+a) + histWidth a k

theorem histWidth_eq (a k : ℕ) : histWidth a k = (1+a)*k := by
  induction k with
  | zero => simp [histWidth]
  | succ k ih => simp [histWidth,ih,Nat.mul_succ,add_comm]

def history (u : Codec A a) : (k : ℕ) → Codec (List A) (histWidth a k)
  | 0 => ⟨fun _ _ => false,fun _ => []⟩
  | k+1 =>
    let v := (one.pair u).pair (history u k)
    ⟨fun l => match l with
      | [] => fun _ => false
      | e::es => v.put ((true,e),es),
     fun w => let t := v.get w; if t.1.1 then t.1.2::t.2 else []⟩

theorem historyGet (u : Codec A a) (ok : ∀ e, u.get (u.put e) = e)
    (k : ℕ) (l : List A) (h : l.length ≤ k) :
    (history u k).get ((history u k).put l) = l := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [history]
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons e es =>
      simp only [history,pairGet,ok,ih es (by simpa using h)]
      rfl

variable {n L : ℕ}
abbrev Flat (n L : ℕ) := Idx n L → Bool
def flatC (n L : ℕ) : Codec (Flat n L) (K n*L) :=
  ⟨fun w j => w (finProdFinEquiv.symm j),panelD n L⟩
@[simp] theorem flatGet (n L : ℕ) (v : Flat n L) :
    (flatC n L).get ((flatC n L).put v) = v := by
  funext j; simp only [flatC,panelD,Equiv.symm_apply_apply]

abbrev Payload (n L : ℕ) :=
  (Bool × Bool) × Log n L × ℕ × Panel n L × (Flat n L × Flat n L) × Word L × Word L
def packetBits (n L : ℕ) :=
  2 + (histWidth (n+(1+K n*L)) (2*L+1) +
    ((L+2) + (K n*L + ((K n*L+K n*L) + (L+L)))))

def format (n L : ℕ) : Codec (Payload n L) (packetBits n L) :=
  (one.pair one).pair ((history (eventC n L) (2*L+1)).pair ((natC (L+2)).pair
    ((panelC n L).pair (((flatC n L).pair (flatC n L)).pair ((wire L).pair (wire L))))))

def mask {I : Type} [DecidableEq I] (r : List I) := fun i => decide (i ∈ r)
def positions {I : Type} [Fintype I] [OrderBits I] (m : I → Bool) :=
  OrderBits.indices.filter m

theorem extMask {I : Type} [Fintype I] [OrderBits I] [DecidableEq I]
    (r : List I) (v w : I → Bool) :
    Extends (positions (mask r)) v w ↔ Extends r v w := by
  simp [Extends,positions,mask,OrderBits.allMem]

def fields (u : Request n L) : Payload n L :=
  let c : Word L := fun _ => false
  let w : Flat n L := fun _ => false
  let p : Panel n L := fun _ => c
  match u with
  | .live l => ((false,false),l,0,p,(w,w),c,c)
  | .count l M => ((false,true),l,M,p,(w,w),c,c)
  | .synth l M r v => ((true,false),l,M,p,(mask r,v),c,c)
  | .finalCode s r v => ((true,true),s.log,0,s.current,(w,w),mask r,v)

def fromFields (y : Payload n L) : Request n L :=
  let (tag,l,m,p,(r,v),z,w) := y
  match tag with
  | (false,false) => .live l
  | (false,true) => .count l m
  | (true,false) => .synth l m (positions r) v
  | (true,true) => .finalCode ⟨l,p⟩ (positions z) w

def encode (u : Request n L) := (format n L).put (fields u)
def decodePacket (n L : ℕ) (w : Word (packetBits n L)) :=
  fromFields ((format n L).get w)

theorem roundTrip (u : Request n L) (h : ValidSize u) :
    decodePacket n L (encode u) = fromFields (fields u) := by
  have hl : (fields u).2.1.length ≤ 2*L+1 := by
    cases u <;> simp [ValidSize,fields] at * <;> omega
  have hm : (fields u).2.2.1 < 2^(L+2) := by
    rw [pow_add]
    have := Nat.two_pow_pos L
    cases u <;> simp only [ValidSize,fields] at h ⊢ <;> omega
  unfold decodePacket encode format
  simp only [pairGet,historyGet _ (eventGet n L) _ _ hl,flatGet,panelGet]
  have e : (natC (L+2)).get ((natC (L+2)).put (fields u).2.2.1) = (fields u).2.2.1 :=
    number_bits _ hm
  rw [e]
  rfl

theorem positionsSize {I : Type} [Fintype I] [OrderBits I] (m : I → Bool) :
    (positions m).length ≤ Fintype.card I :=
  (List.length_filter_le _ _).trans_eq OrderBits.size

theorem packetSpec (D : Instance n L) (u : Request n L) (h : ValidSize u) :
    reply D u = true ↔ ∃ p : Word (firstBits n L), ∀ y : Word (secondBits n L),
      verifier D (decodePacket n L (encode u)) p y = true := by
  rw [roundTrip u h]
  have b : ValidSize (fromFields (fields u)) := by
    cases u with
    | live | count => exact h
    | synth l m r v =>
      exact ⟨h.1,h.2.1,by simpa [Fintype.card_prod] using positionsSize (mask r)⟩
    | finalCode s r v => exact ⟨h.1,by simpa using positionsSize (mask r)⟩
  rw [← binarySpec _ _ b, reply_eq, yes, yes]
  cases u <;> simp only [fromFields,fields,Yes,extMask]

def packetOracle (D : Instance n L) (w : Word (packetBits n L)) : Bool :=
  decide (∃ p : Word (firstBits n L), ∀ y : Word (secondBits n L),
      verifier D (decodePacket n L w) p y = true)

def viaWire (D : Instance n L) (u : Request n L) := packetOracle D (encode u)

theorem wireEq (D : Instance n L) (u : Request n L) (h : ValidSize u) :
    reply D u = viaWire D u := by
  apply Bool.eq_iff_iff.mpr
  rw [viaWire,packetOracle,decide_eq_true_eq]
  exact packetSpec D u h

theorem transport (D : Instance n L) (p : Plan (Request n L) A)
    (h : Only (reply D) ValidSize p) :
    play (viaWire D) p = play (reply D) p ∧ Only (viaWire D) ValidSize p := by
  induction p with
  | done => exact ⟨rfl, trivial⟩
  | ask u k ih =>
    rw [Only] at h
    obtain ⟨e,r⟩ := ih _ h.2
    simp only [play,Only,← wireEq D u h.1,e]
    exact ⟨trivial,h.1,r⟩
end Sparse
