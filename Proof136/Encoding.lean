import Proof136.Language

/- Self-delimiting words. All numbers use unary with a false terminator.
   The unary choice makes the bound coarse but keeps parsing explicit. -/
namespace Sparse.Tableau
variable {X : Type}

def unary (m : Nat) := List.replicate m true ++ [false]

def getNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0,rest)
  | true :: rest => (getNat rest).map fun p => (p.1+1,p.2)

theorem getUnary (m : Nat) (r : List Bool) :
    getNat (unary m ++ r) = some (m,r) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change getNat (true :: (unary k ++ r)) = _
    simp [getNat,ih]

structure Code (X : Type) where
  put : X → List Bool
  get : List Bool → Option (X × List Bool)
  law : ∀ x r, get (put x ++ r) = some (x,r)

def lit (v : Nat) : Code (Fin v × Bool) where
  put p := p.2 :: unary p.1.val
  get
    | [] => none
    | b :: s => do
      let (i,r) ← getNat s
      if h : i < v then some ((⟨i,h⟩,b),r) else none
  law := by
    rintro ⟨i,b⟩ r
    simp [getUnary,i.isLt]

def many (u : Code X) : Nat → List Bool → Option (List X × List Bool)
  | 0, r => some ([],r)
  | k+1, r => do
    let (x,s) ← u.get r
    let (xs,t) ← many u k s
    some (x :: xs,t)

theorem manySpec (u : Code X) (xs : List X) (r : List Bool) :
    many u xs.length (xs.flatMap u.put ++ r) = some (xs,r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [many,u.law,ih]

def sequenceCode (u : Code X) : Code (List X) where
  put xs := unary xs.length ++ xs.flatMap u.put
  get s := do
    let (k,r) ← getNat s
    many u k r
  law xs r := by simp [getUnary,manySpec]

def matrixCode (v : Nat) := sequenceCode (sequenceCode (lit v))

def serialize (q : Question) :=
  unary q.fixed ++ (unary q.guesses ++ (unary q.challenges ++ (unary q.aux ++
    (matrixCode (q.fixed+(q.guesses+q.challenges)+q.aux)).put q.bad)))

def parseQuestion (s : List Bool) : Option Question := do
  let (k,s) ← getNat s
  let (a,s) ← getNat s
  let (j,s) ← getNat s
  let (t,s) ← getNat s
  let (f,r) ← (matrixCode (k+(a+j)+t)).get s
  if r.isEmpty then some ⟨k,a,j,t,f⟩ else none

theorem getFull (u : Code X) (x : X) : u.get (u.put x) = some (x,[]) := by
  simpa using u.law x []

theorem questionRoundTrip (q : Question) : parseQuestion (serialize q) = some q := by
  cases q
  simp [parseQuestion,serialize,getUnary,getFull]

/-- One total language on arbitrary words. Invalid encodings return false. -/
def oracle (s : List Bool) : Bool :=
  match parseQuestion s with
  | none => false
  | some q => answer q

theorem oracleSpec (q : Question) : oracle (serialize q) = answer q := by
  simp [oracle,questionRoundTrip]

theorem flatBound (f : X → List Bool) (xs : List X) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    exact Nat.add_le_add (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem clauseLength (v : Nat) (c : Clause (Fin v)) (h : c.length ≤ 5) :
    ((sequenceCode (lit v)).put c).length ≤ 6+5*(v+1) := by
  have b : (c.flatMap (lit v).put).length ≤ 5*(v+1) := by
    apply le_trans _ (Nat.mul_le_mul_right (v+1) h)
    apply flatBound
    rintro ⟨i,s⟩ _
    simp [lit,unary]
    omega
  change (unary c.length ++ c.flatMap (lit v).put).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (by simp [unary,h]) b

def wordBound (v d : Nat) := v + 4 + (d+1 + d*(6+5*(v+1)))

theorem serializeBound (q : Question) (d : Nat) (h : bounded q.bad d) :
    (serialize q).length ≤ wordBound (q.fixed+(q.guesses+q.challenges)+q.aux) d := by
  let v := q.fixed+(q.guesses+q.challenges)+q.aux
  have b := flatBound (sequenceCode (lit v)).put q.bad (6+5*(v+1))
    (fun c hc => clauseLength v c (h.2 c hc))
  have size : ((matrixCode v).put q.bad).length ≤ d+1 + d*(6+5*(v+1)) := by
    change (unary q.bad.length ++ q.bad.flatMap (sequenceCode (lit v)).put).length ≤ _
    rw [List.length_append, ← h.1]
    exact Nat.add_le_add (by simp [unary]) b
  unfold v at size
  simp only [serialize,List.length_append,unary,List.length_replicate,List.length_cons,
    List.length_nil,wordBound]
  omega

end Sparse.Tableau
