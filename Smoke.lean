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

-- The sparse grid is used when even one full address costs more than L replies.
open Sparse.Horizon
#guard extent 0 4 == 1
#guard grid 0 4 0 == 0
#guard grid 0 4 1 == 1
#guard grid 0 4 2 == 2
#guard depthBits 32 (Sparse.codeLen 32 0) == 24
#guard quota 32 (Sparse.codeLen 32 0) == 4
#guard grid 32 12 (1*64^3) == 1
#guard grid 32 12 (6*64^3+3*64^2+2*64+1) == 39
#guard grid 32 12 (33*64^3) == 2^32
#guard shrink 0 == 0
#guard shrink 1 == 0
#guard shrink 15 == 8
#guard total 0 4 == 69
#guard total 32 12 == 1613
def checkWeight (x : Sparse.Word 8) :=
  runBit Fin.elim0 (code (lightBits 4 (fixed (d:=0) x)))
#guard checkWeight ![true,false,false,false,false,false,false,true]
#guard !(checkWeight ![true,false,true,false,false,false,false,true])
-- Exercise install and the dead-state drain with a stub at the logical
-- request boundary, without materializing the full serialized game.
#guard (Sparse.play (fun _ => false) (Sparse.Horizon.install (blank 0 4))).2 == 1
#guard (Sparse.play (fun _ => false) (Sparse.Horizon.update (Sparse.circuits 0 0) ⟨0,by decide⟩ true none)).2 == 0
#guard (Sparse.play (fun _ => false) (Sparse.Horizon.install (blank 0 4))).1.isNone

-- Round-trip the same AND gate through MCSP-135's original big-endian parser.
def oldAnd := Sparse.Format135.exportCode 2 1 andCode
#guard oldAnd.length == Sparse.Format135.size 2 1
#guard Sparse.Format135.parse 2 1 oldAnd 0 == some false
#guard Sparse.Format135.parse 2 1 oldAnd 1 == some false
#guard Sparse.Format135.parse 2 1 oldAnd 2 == some false
#guard Sparse.Format135.parse 2 1 oldAnd 3 == some true
#guard Sparse.Format135.parse 2 1 (false :: oldAnd) 3 == none
#guard Sparse.Format135.parse 2 1 (oldAnd.take (oldAnd.length - 1)) 3 == none

-- Published comparison, using the common MCSP-136 description length.
#guard Sparse.codeLen 32 32 == 686
#guard Sparse.callLimit 32 32 == 7958871160
#guard total 32 (Sparse.codeLen 32 32) == 1034589

-- Short language, zero gates, malformed requests, teacher order, and sizes.
#guard !Sparse.Short.language []
#guard !Sparse.Short.language [false]
#guard !Sparse.Short.language [false,false]
#guard (Sparse.Ordered.first (n:=2) (fun _ => false) (fun x => decide (x.val ≥ 2))) == some 2
#guard (Sparse.Ordered.first (n:=2) (fun _ => true) (fun _ => true)).isNone
#guard Sparse.Short.size 32 32 == 49562
#guard Sparse.Short.aLen 32 32 == 102511203424
#guard Sparse.Short.bLen 32 32 == 51255602038
#guard Sparse.Horizon.reps 32 686 == 330
#guard Sparse.Horizon.trials 32 686 == 226413
#guard Nat.log2 65536 == 16 && 2*Nat.log2 65536 ≤ 226 && 226 ≤ 65536
