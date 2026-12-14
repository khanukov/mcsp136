import Proof136.FiniteControl
import Proof136.Encoding
import Proof136.Packet
import Proof136.Circuit

namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1

variable (n s : Nat)
abbrev P := packetBits n (codeLen n s)
abbrev F := firstBits n (codeLen n s)
abbrev J := secondBits n (codeLen n s)
abbrev K0 := (n+1+(s+1)) + P n s
abbrev inputWidth := K0 n s + (F n s + J n s)

def header (m : Nat) : Word (m+1) := fun i => decide (i.val < m)
def publicInput (w : Word (P n s)) : Word (K0 n s) :=
  Fin.append (Fin.append (header n) (header s)) w
def machineInput (w : Word (P n s)) (p : Word (F n s)) (y : Word (J n s)) :=
  Fin.append (publicInput n s w) (Fin.append p y)

def test (w : Word (P n s)) (p : Word (F n s)) (y : Word (J n s)) :=
  verifier (circuits n s) (decodePacket n (codeLen n s) w) p y

variable (M : UniformTM) (e : Nat)

/-- One instance of the implementation obligation, including literal rejection. -/
def realizes := ∀ w p y,
  DecidesWithin M (polyClock e (inputWidth n s)) (machineInput n s w p y) (test n s w p y)

/-- This is the open uniform obligation. The machine and its exponent are
    chosen outside both parameter quantifiers. -/
def implementsAll := ∀ n s, realizes n s M e

def send (w : Word (P n s)) : List Bool :=
  serialize (question M e (F n s) (J n s) (publicInput n s w))

def limit :=
  let N := inputWidth n s
  let B := polyClock e N
  wordBound (N+(B+1)*width M N B) (K0 n s + clauses M N B)

theorem sendBound (w : Word (P n s)) : (send n s M e w).length ≤ limit n s M e := by
  have h := questionBound M e (F n s) (J n s) (publicInput n s w)
  exact serializeBound _ _ h.2

theorem sendSpec (h : realizes n s M e) (w : Word (P n s)) :
    oracle (send n s M e w) = packetOracle (circuits n s) w := by
  apply Bool.eq_iff_iff.mpr
  rw [send,oracleSpec,questionSpec,packetOracle,decide_eq_true_eq]
  exact exists_congr fun p => forall_congr' fun y => decidesAccept _ _ _ (h w p y)

def replies (u : Request n (codeLen n s)) : Bool :=
  oracle (send n s M e (encode u))

theorem repliesEq (h : realizes n s M e) :
    replies n s M e = viaWire (circuits n s) := by
  funext u
  exact sendSpec n s M e h (encode u)

/-- The finite control stores the parameters. It need only be correct
    on inputs with their prescribed header. -/
def finiteTest (v : Word (inputWidth n s)) : Bool :=
  let parts := pairD (pairD (wire (n+1+(s+1))).get (wire (P n s)).get)
    (pairD (wire (F n s)).get (wire (J n s)).get) v
  test n s parts.1.2 parts.2.1 parts.2.2

def fallback := finiteMachine (finiteTest n s)

theorem fallbackSize : (fallback n s).stateCount = 2 + (inputWidth n s + 1)*2^inputWidth n s := rfl

theorem fallbackSpec : realizes n s (fallback n s) 1 := by
  intro w p y
  have h : finiteTest n s (machineInput n s w p y) = test n s w p y := by
    simp only [finiteTest,pairD,wire,machineInput,publicInput,Fin.append_left,
      Fin.append_right,id_eq]
  rw [← h]
  exact finiteDecides _ _

theorem packetToQBF (w : Word (P n s)) :
    oracle (send n s (fallback n s) 1 w) = packetOracle (circuits n s) w ∧
    (send n s (fallback n s) 1 w).length ≤ limit n s (fallback n s) 1 :=
  ⟨sendSpec n s _ _ (fallbackSpec n s) w,sendBound n s _ _ w⟩

end Sparse.Tableau
