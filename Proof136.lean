import Proof136.TwoSAT
import Proof136.PacketMachine
import Proof136.Learning
import Proof136.Local
import Proof136.Circuit

namespace Sparse
variable {n L : ℕ} (D : Instance n L) (f : Table n)

-- Sequential interface. The next state depends only on the previous
-- memory, address, bit and answers during this step.
def step (O : Request n L → Bool) (E : Eval n L) (x : Addr n) (b : Bool)
    (v : Option (Memory n L) × ℕ) : Option (Memory n L) × ℕ :=
  let z := play O (update E x b v.1)
  (z.1,v.2 + z.2)

def prefixRun (O : Request n L → Bool) : ℕ → Option (Memory n L) × ℕ
  | 0 => play O (install [])
  | k+1 => if h : k < 2^n then
      step O D.eval ⟨k,h⟩ (f ⟨k,h⟩) (prefixRun O k)
    else (none,0)

def driver (O : Request n L → Bool) :=
  let s := prefixRun D f O (2^n)
  let t := play O (finish s.1)
  (t.1,s.2 + t.2)

theorem prefixEq (O : Request n L → Bool) (k : ℕ) :
    prefixRun D f O k = play O (scan D f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixRun,scan]
    split
    next h =>
      let next := update D.eval ⟨k,h⟩ (f ⟨k,h⟩)
      rw [ih]
      generalize e : play O (scan D f k) = v
      obtain ⟨s,t⟩ := v
      generalize e' : play O (next s) = z
      obtain ⟨s',t'⟩ := z
      change (play O (next s) |>.1, t + (play O (next s)).2) = _
      rw [e']
      exact (chain O _ next e e').symm
    · rfl

theorem driverEq (O : Request n L → Bool) :
    driver D f O = play O (search D f) := by
  unfold driver search
  rw [prefixEq]
  generalize e : play O (scan D f (2^n)) = v
  obtain ⟨s,t⟩ := v
  change ((play O (finish s)).1, t + (play O (finish s)).2) = _
  generalize e' : play O (finish s) = z
  obtain ⟨o,j⟩ := z
  exact (chain O _ finish e e').symm

theorem memoryBound (k : ℕ) (hk : k ≤ 2^n) (s : Memory n L)
    (h : (prefixRun D f (reply D) k).1 = some s) : s.log.length ≤ 2*L := by
  rw [reply_eq,prefixEq] at h
  obtain ⟨v,t,e,a⟩ := scanInv D f k hk
  rw [e] at h
  change v = some s at h
  subst v
  exact activeBound D f (s := s) (k := k) (t := t) a

theorem generalSearch :
    Correct D f (driver D f (reply D)).1 ∧
    (driver D f (reply D)).2 ≤ (2*L+1)*(1+L+K n*L)+1+L ∧
    Only (reply D) ValidSize (search D f) := by
  rw [reply_eq,driverEq]
  obtain ⟨o,t,e,c,b⟩ := streamSearch D f
  rw [e]
  exact ⟨c,b,searchOnly D f⟩

def IsCircuitAnswer (s : ℕ) (tab : Table n) : Option (Word (codeLen n s)) → Prop
  | some w => legal n (parse n s w) = true ∧ ∀ x, computes (parse n s w) x = tab x
  | none => ¬ ∃ g : Net s, legal n g = true ∧ ∀ x, computes g x = tab x

/-- No predictor, sampling lemma, oracle promise, or resource assumption as input. -/
theorem mcsp136 (n s : ℕ) (tab : Table n) :
    let L := codeLen n s
    let C := circuits n s
    let result := driver C tab (reply C)
    IsCircuitAnswer s tab result.1 ∧
    result.2 ≤ (2*L+1)*(1+L+K n*L)+1+L ∧
    Only (reply C) ValidSize (search C tab) ∧
    (∀ k ≤ 2^n, ∀ m, (prefixRun C tab (reply C) k).1 = some m → m.log.length ≤ 2*L) ∧
    (∀ u : Request n L, ValidSize u →
      (reply C u = true ↔ ∃ p : Word (firstBits n L), ∀ y : Word (secondBits n L),
          verifier C u p y = true) ∧
      Fintype.card (ProofBits u) ≤ 2^firstBits n L ∧
      Fintype.card (Challenge n L) = 2^secondBits n L) := by
  obtain ⟨ok,costOk,qOk⟩ := generalSearch (circuits n s) tab
  refine ⟨?_,costOk,qOk,memoryBound _ _,fun u h => ⟨binarySpec _ u h,widths u h⟩⟩
  generalize e : (driver (circuits n s) tab (reply (circuits n s))).1 = v at ok ⊢
  cases v with
  | some w => exact ok
  | none =>
    rintro ⟨g,h,hg⟩
    apply ok
    refine ⟨pack n s g,?_⟩
    unfold Solves
    simp only [circuits,coverage g h]
    exact ⟨h,hg⟩

theorem transportPrefix (k : ℕ) (hk : k ≤ 2^n) :
    prefixRun D f (viaWire D) k = prefixRun D f (reply D) k := by
  rw [prefixEq,prefixEq]
  apply (transport D _ _).1
  rw [reply_eq]
  exact scanOnly D f k hk

/-- Main finite theorem with the actual binary query interface. -/
theorem binaryMCSP (n s : ℕ) (tab : Table n) :
    let L := codeLen n s
    let C := circuits n s
    let result := driver C tab (viaWire C)
    IsCircuitAnswer s tab result.1 ∧
    result.2 ≤ (2*L+1)*(1+L+K n*L)+1+L ∧
    Only (viaWire C) ValidSize (search C tab) ∧
    (∀ k ≤ 2^n, ∀ m, (prefixRun C tab (viaWire C) k).1 = some m → m.log.length ≤ 2*L) ∧
    (∀ u : Request n L, ValidSize u →
      (viaWire C u = true ↔ ∃ p : Word (firstBits n L), ∀ y : Word (secondBits n L),
          verifier C (decodePacket n L (encode u)) p y = true)) := by
  obtain ⟨correct,costBound,safe,mem,_⟩ := mcsp136 n s tab
  obtain ⟨same,legal⟩ := transport _ _ safe
  rw [← driverEq,← driverEq] at same
  refine ⟨same.symm ▸ correct,same.symm ▸ costBound,legal,?_,?_⟩
  · intro k le m e
    rw [transportPrefix _ _ k le] at e
    exact mem k le m e
  · intro u h
    rw [← wireEq _ u h]
    exact packetSpec _ u h

/-- Payload bound excludes the external input cursor and the proof's accounting counter. -/
theorem localResources (k : ℕ) (hk : k ≤ 2^n) :
    let state := (prefixRun D f (viaWire D) k).1
    let codec := memoryC n L
    codec.get (codec.put state) = state ∧
    (play (viaWire D) (install [])).2 ≤ cost n L ∧
    (∀ x b, (play (viaWire D) (update D.eval x b state)).2 ≤ cost n L) ∧
    (play (viaWire D) (finish state)).2 ≤ L+1 := by
  have h : ∀ m, (prefixRun D f (viaWire D) k).1 = some m → m.log.length ≤ 2*L := by
    rw [transportPrefix _ _ k hk]
    exact memoryBound _ _ k hk
  exact ⟨restore _ h,installCost _ _ (by simp),fun x b => updateCost _ x b _ h,outputCost _ _ h⟩

open Pnp3.Complexity.Uniform.V1

/-- One fixed language of bit strings for every n and s. The size bound
    is parametric in the control size and clock. -/
def FixedResult (n s : Nat) (tab : Table n) (M : UniformTM) (e : Nat) : Prop :=
  let L := codeLen n s
  let C := circuits n s
  let O := Tableau.replies n s M e
  let result := driver C tab O
  IsCircuitAnswer s tab result.1 ∧
  result.2 ≤ (2*L+1)*(1+L+K n*L)+1+L ∧
  Only O ValidSize (search C tab) ∧
  (∀ k ≤ 2^n, ∀ m, (prefixRun C tab O k).1 = some m → m.log.length ≤ 2*L) ∧
  (∀ w, (Tableau.send n s M e w).length ≤ Tableau.limit n s M e)

theorem fixedResultOfMachine (n s : Nat) (tab : Table n) (M : UniformTM) (e : Nat)
    (h : Tableau.realizes n s M e) : FixedResult n s tab M e := by
  unfold FixedResult
  rw [Tableau.repliesEq _ _ _ _ h]
  obtain ⟨correct,count,safe,mem,_⟩ := binaryMCSP n s tab
  exact ⟨correct,count,safe,mem,Tableau.sendBound _ _ _ _⟩

/-- Unconditional finite result. This compiler uses a distinct, exponentially
    large control for each pair n,s. No efficient machine assumption is hidden. -/
theorem fixedOracleMCSP (n s : Nat) (tab : Table n) :
    FixedResult n s tab (Tableau.fallback n s) 1 :=
  fixedResultOfMachine n s tab _ _ (Tableau.fallbackSpec n s)

/-- The uniform version exposes exactly the machine assumption it consumes.
    Query construction time and driver time are separate obligations. -/
theorem uniformOracleMCSP (M : UniformTM) (e : Nat) (h : Tableau.implementsAll M e) :
    ∀ n s (tab : Table n), FixedResult n s tab M e :=
  fun n s tab => fixedResultOfMachine n s tab M e (h n s)
end Sparse
