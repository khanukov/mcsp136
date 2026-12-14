import Proof136.MatrixProgram
import Proof136.Reader

namespace Sparse.Stack
open Tableau
variable {a b n s : ℕ}

def issue (a b : ℕ) (t : E (a+b)) := true :: packProgram a b (code t)

theorem issueSpec (t : E (a+b)) :
    fixedLanguage (issue a b t) = true ↔
      ∃ p : Word a, ∀ y : Word b, (ev (Fin.append p y) t).b = true := by
  rw [issue,programTruth]
  simp [runBit,execCode]

def wireCost (d k : ℕ) := 1+ (d+2 + (k+1+k*(19+d)))

theorem issueCost (t : E (a+b)) {k : ℕ} (h : size t ≤ k) :
    (issue a b t).length ≤ wireCost (a+b) k := by
  have z := flatBound natCode.put (code t) (19+(a+b)) (by
    intro i hi
    have e := codeMax t i hi
    simp [natCode,unary]
    omega)
  rw [codeSize] at z
  have u := Nat.mul_le_mul_right (19+(a+b)) h
  change (true :: (unary a ++ (unary b ++
    (unary (code t).length ++ (code t).flatMap natCode.put)))).length ≤ _
  simp only [List.length_cons,List.length_append,unary,List.length_replicate,List.length_nil,
    codeSize,wireCost]
  omega

def first (a b : ℕ) : Tape (a+b) a := fun i => .inr (Fin.castAdd b i)
def second (a b : ℕ) : Tape (a+b) b := fun i => .inr (Fin.natAdd a i)
theorem firstRead (p : Word a) (y : Word b) : bits (Fin.append p y) (first a b) = p := by
  funext i
  exact Fin.append_left p y i
theorem secondRead (p : Word a) (y : Word b) : bits (Fin.append p y) (second a b) = y := by
  funext i
  exact Fin.append_right p y i

def writeRequest (u : Request n (codeLen n s)) :=
  let a := firstBits n (codeLen n s)
  let b := secondBits n (codeLen n s)
  issue a b (program u (first a b) (second a b))
def calls (n s : ℕ) (u : Request n (codeLen n s)) := fixedLanguage (writeRequest u)
def maxBits (n s : ℕ) :=
  wireCost (firstBits n (codeLen n s)+secondBits n (codeLen n s)) (budget n s)

theorem matchesRequest (u : Request n (codeLen n s)) (hu : ValidSize u) :
    calls n s u = reply (circuits n s) u := by
  apply Bool.eq_iff_iff.mpr
  unfold calls writeRequest
  rw [issueSpec,binarySpec _ u hu]
  simp only [programSpec _ _ hu,firstRead,secondRead]

theorem requestBound (u : Request n (codeLen n s)) (hu : ValidSize u) :
    (writeRequest u).length ≤ maxBits n s :=
  issueCost _ (programCost u hu _ _)

variable {A : Type}
theorem compiledRun (p : Plan (Request n (codeLen n s)) A)
    (h : Only (reply (circuits n s)) ValidSize p) :
    play (calls n s) p = play (reply (circuits n s)) p ∧
    Only (calls n s) (fun u => ValidSize u ∧ (writeRequest u).length ≤ maxBits n s) p := by
  induction p with
  | done => simp only [play,Only,and_self]
  | ask u f ih =>
    rw [Only] at h
    obtain ⟨e,h'⟩ := ih _ h.2
    simp only [play,Only,matchesRequest u h.1,e]
    exact ⟨trivial,⟨h.1,requestBound u h.1⟩,h'⟩

end Sparse.Stack
