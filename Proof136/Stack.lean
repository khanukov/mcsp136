import Proof136.Encoding
import Proof136.Binary

/- A fixed straight-line word machine. All input-dependent work is
   performed by the displayed instructions. No instruction accepts code,
   a function, an oracle or a cost annotation as an operand. -/
namespace Sparse.Stack

inductive Cell where
  | bit (b : Bool)
  | num (n : ℕ)
  | vec (v : List Bool)
def Cell.b : Cell → Bool | .bit t => t | _ => false
def Cell.n : Cell → ℕ | .num t => t | _ => 0
def Cell.v : Cell → List Bool | .vec t => t | _ => []

inductive U where
  | neg | indicator | value | inc
inductive B where
  | both | either | same | smaller | equal | add | mod | cons | read

def uop (a : Cell) : U → Cell
  | .neg => .bit (!a.b)
  | .indicator => .num (if a.b then 1 else 0)
  | .value => .num (BitVec.ofBoolListLE a.v).toNat
  | .inc => .num (a.n+1)

def bop (a b : Cell) : B → Cell
  | .both => .bit (a.b && b.b)
  | .either => .bit (a.b || b.b)
  | .same => .bit (a.b == b.b)
  | .smaller => .bit (decide (a.n < b.n))
  | .equal => .bit (decide (a.n = b.n))
  | .add => .num (a.n + b.n)
  | .mod => .num (a.n % b.n)
  | .cons => .vec (a.b :: b.v)
  | .read => .bit (a.v.getD b.n false)

def extend (v active tag l r : Cell) : Cell :=
  let a := v.v.getD l.n false
  let b := v.v.getD r.n false
  .vec (if active.b then v.v ++ [if tag.n = 0 then a && b else if tag.n = 1 then a || b else !a]
    else v.v)

inductive E (d : ℕ) where
  | arg (i : Fin d)
  | lit (v : Bool)
  | nil
  | zero
  | unary (op : U) (x : E d)
  | binary (op : B) (x y : E d)
  | mux (x y z : E d)
  | gate (v active tag l r : E d)

variable {d : ℕ}

def ev (ρ : Word d) : E d → Cell
  | .arg i => .bit (ρ i)
  | .lit b => .bit b
  | .nil => .vec []
  | .zero => .num 0
  | .unary op x => uop (ev ρ x) op
  | .binary op x y => bop (ev ρ x) (ev ρ y) op
  | .mux x y z => if (ev ρ x).b then ev ρ y else ev ρ z
  | .gate v f t l r => extend (ev ρ v) (ev ρ f) (ev ρ t) (ev ρ l) (ev ρ r)

def size : E d → ℕ
  | .arg _ | .lit _ | .nil | .zero => 1
  | .unary _ x => size x + 1
  | .binary _ x y => size x + size y + 1
  | .mux x y z => size x + size y + size z + 1
  | .gate v f t l r => size v + size f + size t + size l + size r + 1

def uid : U → ℕ | .neg => 4 | .indicator => 5 | .value => 6 | .inc => 7
def bid : B → ℕ
  | .both => 8 | .either => 9 | .same => 10 | .smaller => 11 | .equal => 12
  | .add => 13 | .mod => 14 | .cons => 15 | .read => 16

def code : E d → List ℕ
  | .arg i => [19 + i.val]
  | .lit b => [if b then 1 else 0]
  | .nil => [2]
  | .zero => [3]
  | .unary op x => code x ++ [uid op]
  | .binary op x y => code x ++ code y ++ [bid op]
  | .mux x y z => code x ++ code y ++ code z ++ [17]
  | .gate v f t l r => code v ++ code f ++ code t ++ code l ++ code r ++ [18]

inductive Op where
  | bit (b : Bool)
  | nil
  | zero
  | unary (o : U)
  | binary (o : B)
  | mux
  | gate

def decode (ρ : Word d) (op : ℕ) : Op :=
  if 19 ≤ op then
    .bit (if h' : op-19 < d then ρ ⟨op-19,h'⟩ else false)
  else
    match op with
    | 0 => .bit false
    | 1 => .bit true
    | 2 => .nil
    | 3 => .zero
    | 4 => .unary .neg
    | 5 => .unary .indicator
    | 6 => .unary .value
    | 7 => .unary .inc
    | 8 => .binary .both
    | 9 => .binary .either
    | 10 => .binary .same
    | 11 => .binary .smaller
    | 12 => .binary .equal
    | 13 => .binary .add
    | 14 => .binary .mod
    | 15 => .binary .cons
    | 16 => .binary .read
    | 17 => .mux
    | _ => .gate

def perform (op : Op) (s : List Cell) : List Cell :=
  match op,s with
  | .bit b,_ => .bit b :: s
  | .nil,_ => .vec [] :: s
  | .zero,_ => .num 0 :: s
  | .unary o,a::t => uop a o :: t
  | .binary o,b::a::t => bop a b o :: t
  | .mux,z::y::x::t => (if x.b then y else z) :: t
  | .gate,r::l::k::f::v::t => extend v f k l r :: t
  | _,_ => []

def tick (ρ : Word d) (s : List Cell) (op : ℕ) := perform (decode ρ op) s

theorem codeSize (x : E d) : (code x).length = size x := by
  induction x <;> simp_all [code,size,add_assoc]

theorem codeMax (x : E d) : ∀ i ∈ code x, i < 19+d := by
  induction x with
  | arg i => simp [code]
  | lit b => cases b <;> simp [code]; omega
  | nil | zero => simp [code]; omega
  | unary op x h =>
    have : uid op < 19 := by cases op <;> decide
    simp only [code,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨h,by omega⟩
  | binary op x y h g =>
    have : bid op < 19 := by cases op <;> decide
    simp only [code,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨h,g⟩,by omega⟩
  | mux x y z h g k =>
    simp only [code,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨⟨h,g⟩,k⟩,by omega⟩
  | gate v f t l r a b c e g =>
    simp only [code,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,g⟩,by omega⟩

theorem execCode (ρ : Word d) (x : E d) (s : List Cell) :
    (code x).foldl (tick ρ) s = ev ρ x :: s := by
  induction x generalizing s with
  | arg i => simp [code,tick,decode,perform,ev]
  | lit b => cases b <;> rfl
  | nil | zero => rfl
  | unary op x h =>
    simp only [code,List.foldl_append,h,ev]
    cases op <;> rfl
  | binary op x y h g =>
    simp only [code,List.foldl_append,h,g,ev]
    cases op <;> rfl
  | mux x y z h g k =>
    simp only [code,List.foldl_append,h,g,k,ev]
    rfl
  | gate v f t l r a b c e g =>
    simp only [code,List.foldl_append,a,b,c,e,g,ev]
    rfl

end Sparse.Stack
