import Proof136

-- Regression tests only. No proof file imports this file.
open Sparse.Tableau Pnp3.Complexity.Uniform.V1

-- The empty CNF is true, so its negation is false. One empty clause reverses this.
#guard oracle (serialize ⟨0,0,0,0,[]⟩) == false
#guard oracle (serialize ⟨0,0,0,0,[[]]⟩) == true
#guard oracle [] == false
#guard oracle (serialize ⟨0,0,0,0,[[]]⟩ ++ [true]) == false
#guard oracle [false,false,false,false,true,false,true,false,true,false] == false
-- A guess can falsify its own positive literal. A universal bit can satisfy it.
#guard oracle (serialize ⟨0,1,0,0,[[(0,true)]]⟩) == true
#guard oracle (serialize ⟨0,0,1,0,[[(0,true)]]⟩) == false
-- p must be fixed before seeing y. Bad iff p differs from y.
#guard oracle (serialize ⟨0,1,1,0,[[(0,true),(1,true)],[(0,false),(1,false)]]⟩) == false

def readFirst : UniformTM where
  stateCount := 3
  start := 0
  accept := 1
  reject := 2
  accept_ne_reject := by decide
  rawStep _ s := (if s == some true then 1 else 2,s,.right)

def checkRun (B : Nat) (x : Bitstring 1) (b : Bool) : Bool := by
  let v := Sum.elim x (actual readFirst 1 B x)
  exact decide (∀ c ∈ compile readFirst 1 B b, ∃ p ∈ c, v p.1 = p.2)

#guard checkRun 0 (fun _ => true) false
#guard checkRun 1 (fun _ => true) true
#guard !(checkRun 1 (fun _ => true) false)
#guard checkRun 2 (fun _ => false) false
#guard checkRun 2 (fun _ => true) true
#guard (compile readFirst 1 2 true).length == clauses readFirst 1 2
