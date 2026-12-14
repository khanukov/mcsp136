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

open Sparse.Stack
-- Check the actual padded matrix with concrete assignments. The formal
-- theorem handles both quantifier blocks without enumerating all padding.
def testWord (w : List Bool) (x y : Bool) := checkWord w (fun _ => x) (fun _ => y)
#guard testWord (issue 1 0 (.arg 0)) true false
#guard !(testWord (issue 0 1 (.arg 0)) true false)
#guard !(testWord (issue 1 1 (same (.arg 0) (.arg 1))) true false)
#guard testWord (issue 0 0 (eqn (.binary .mod (small 13) (small 5)) (small 3))) false false
#guard !(testWord (issue 0 0 (.lit true) ++ [false]) false false)
#guard !(fixedLanguage [true,true])
#guard !(testWord (true :: packProgram 0 0 [18]) true true)
#guard !(testWord (false :: packProgram 0 0 [1]) true true)

-- Two free inputs, one AND with source indices 2,3 and output index 4.
def andCode : Sparse.Word (Sparse.codeLen 2 1) :=
  Sparse.pack 2 1 (![1,4,0,2,3] : Fin 5 → ℕ)
def atAnd (x y : Bool) : Bool :=
  let c : Candidate 0 2 1 := fixed andCode
  runBit Fin.elim0 (code (conj (check c) (atAddr c (fixed ![x,y]))))
#guard atAnd true true
#guard !(atAnd true false)
#guard !(atAnd false true)
#guard !(atAnd false false)
