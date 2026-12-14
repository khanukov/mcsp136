import Proof136.Projection
import Proof136.StreamLower
import Proof136.Bridge135
import Proof136.OnePass
import Proof136.FormulaProgram
import Proof136.Rates
import Proof136.StackBounds
import Proof136.Polynomial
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

/-- Sum of the actual serialized request lengths along the selected branch. -/
def written {n s : ℕ} {A : Type} :
    Plan (Request n (codeLen n s)) A → ℕ
  | .done _ => 0
  | .ask u f => (Stack.writeRequest u).length + written (f (Stack.calls n s u))

theorem writtenBound {n s : ℕ} {A : Type} (p : Plan (Request n (codeLen n s)) A)
    (h : Only (Stack.calls n s)
      (fun u => ValidSize u ∧ (Stack.writeRequest u).length ≤ Stack.maxBits n s) p) :
    written p ≤ (play (Stack.calls n s) p).2 * Stack.maxBits n s := by
  induction p with
  | done => exact Nat.zero_le _
  | ask u k ih =>
    rw [Only] at h
    simp only [written,play,Nat.succ_mul]
    exact (Nat.add_le_add h.1.2 (ih _ h.2)).trans_eq (Nat.add_comm _ _)

def callLimit (n s : ℕ) :=
  let L := codeLen n s
  (2*L+1)*(1+L+K n*L)+1+L

theorem shortPrefix (n s : ℕ) (tab : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    prefixRun (circuits n s) tab (Stack.calls n s) i =
      prefixRun (circuits n s) tab (reply (circuits n s)) i := by
  rw [prefixEq,prefixEq]
  exact (Stack.compiledRun _ (by rw [reply_eq]; exact scanOnly _ _ _ hi)).1

theorem stackLocal (n s : ℕ) (tab : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let L := codeLen n s
    let C := circuits n s
    let O := Stack.calls n s
    let st := (prefixRun C tab O i).1
    let codec := memoryC n L
    codec.get (codec.put st) = st ∧
    (play O (install [])).2 ≤ cost n L ∧
    (∀ x b, (play O (update C.eval x b st)).2 ≤ cost n L) ∧
    (play O (finish st)).2 ≤ L+1 := by
  let C := circuits n s
  let st := (prefixRun C tab (Stack.calls n s) i).1
  have lim (m) (he : st = some m) : m.log.length ≤ 2*codeLen n s := by
    unfold st C at he
    rw [shortPrefix _ _ _ _ hi] at he
    exact memoryBound _ _ _ hi _ he
  have eq {A : Type} (p : Plan (Request n (codeLen n s)) A)
      (h : Only (reply C) ValidSize p) : play (Stack.calls n s) p = play (viaWire C) p :=
    (Stack.compiledRun p h).1.trans (transport C p h).1.symm
  have boot (l : Log n (codeLen n s)) (h : l.length ≤ 2*codeLen n s+1) :
      (play (Stack.calls n s) (install l)).2 ≤ cost n (codeLen n s) := by
    rw [eq _ (by rw [reply_eq]; exact installOnly _ _ h)]
    exact installCost _ _ h
  refine ⟨restore st lim,boot [] (by simp),?_,?_⟩
  · intro x b
    change (play _ (update C.eval x b st)).2 ≤ _
    cases hs : st with
    | none => exact Nat.zero_le _
    | some m =>
      rw [update]
      split
      · exact Nat.zero_le _
      · exact boot _ (Nat.succ_le_succ (lim m hs))
  · have safe : Only (reply C) ValidSize (finish st) := by
      cases hs : st with
      | none => trivial
      | some m =>
        simp only [finish,Only]
        refine ⟨⟨lim m hs,by simp⟩,?_⟩
        split
        · apply seqOnly _ _ _ (by trivial)
          exact extractOnly _ (fun r v hr => ⟨lim m hs,by simpa using hr⟩)
        · trivial
    change (play _ (finish st)).2 ≤ _
    rw [eq _ safe]
    exact outputCost C st lim

/-- One fixed bit-string oracle. The request size, aggregate traffic,
    call bound and persistent payload have simultaneous polynomial bounds. -/
theorem shortOracleMCSP :
    ∃ e : ℕ, ∀ n s (tab : Table n),
      let L := codeLen n s
      let C := circuits n s
      let O := Stack.calls n s
      let r := driver C tab O
      IsCircuitAnswer s tab r.1 ∧ r.2 ≤ callLimit n s ∧
      Only O (fun u => ValidSize u ∧ (Stack.writeRequest u).length ≤ Stack.maxBits n s)
        (search C tab) ∧
      written (search C tab) ≤ callLimit n s * Stack.maxBits n s ∧
      callLimit n s + Stack.maxBits n s + callLimit n s * Stack.maxBits n s +
        memoryBits n L ≤ (n+s+2)^e := by
  have hp := Stack.plusPoly (Stack.plusPoly (Stack.plusPoly Stack.callPoly Stack.lengthPoly)
    (Stack.timesPoly Stack.callPoly Stack.lengthPoly)) Stack.memoryPoly
  obtain ⟨e,poly⟩ := hp
  refine ⟨e,?_⟩
  intro n s tab
  obtain ⟨ok,count,safe,_⟩ := mcsp136 n s tab
  obtain ⟨same,h⟩ := Stack.compiledRun _ safe
  rw [← driverEq,← driverEq] at same
  dsimp only
  rw [same]
  refine ⟨ok,count,h,?_,poly n s⟩
  have b := writtenBound _ h
  rw [← driverEq,same] at b
  exact b.trans (Nat.mul_le_mul_right _ count)


/-- The cursor saturates one position past the end. Reply counts are
    observational. The client never branches on the count. -/
abbrev Cursor (n s : ℕ) := ℕ × Option (Memory n (codeLen n s)) × ℕ
def beginStream (n s : ℕ) : Cursor n s :=
  (0,play (Stack.calls n s) (install []))
def feed (n s : ℕ) (v : Cursor n s) (b : Bool) : Cursor n s :=
  if h : v.1 < 2^n then
    (v.1+1,step (Stack.calls n s) (circuits n s).eval ⟨v.1,h⟩ b v.2)
  else (2^n+1,v.2)

/-- The outer none denotes malformed length. Inner none denotes no circuit. -/
def streamWord (n s : ℕ) (xs : List Bool) : Option (Option (Word (codeLen n s)) × ℕ) :=
  let v := xs.foldl (feed n s) (beginStream n s)
  if v.1 = 2^n then
    let z := play (Stack.calls n s) (finish v.2.1)
    some (z.1,v.2.2+z.2)
  else none

theorem cursorLength (n s : ℕ) (xs : List Bool) :
    (xs.foldl (feed n s) (beginStream n s)).1 = min xs.length (2^n+1) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,feed]
    simp only [ih,List.length_append,List.length_singleton]
    split <;> simp only <;> omega

theorem lengthError (n s : ℕ) (xs : List Bool) :
    streamWord n s xs = none ↔ xs.length ≠ 2^n := by
  unfold streamWord
  simp only [cursorLength]
  split <;> simp <;> omega

theorem fedPrefix (n s : ℕ) (tab : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    (List.ofFn (fun j : Fin i => tab (j.castLE hi))).foldl (feed n s) (beginStream n s) =
      (i,prefixRun (circuits n s) tab (Stack.calls n s) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h := ih (Nat.le_of_lt hi)
    change feed n s ((List.ofFn (fun j : Fin i => tab (j.castLE (Nat.le_of_lt hi)))).foldl
      (feed n s) (beginStream n s)) _ = _
    rw [h,feed,prefixRun]
    simp only [dif_pos (show i < 2^n from hi)]
    rfl

theorem streamExact (n s : ℕ) (tab : Table n) :
    streamWord n s (List.ofFn tab) = some (driver (circuits n s) tab (Stack.calls n s)) := by
  have h := fedPrefix n s tab (2^n) le_rfl
  change (List.ofFn tab).foldl (feed n s) (beginStream n s) = _ at h
  unfold streamWord
  rw [h]
  simp [driver]


/-- Arithmetic for the conditional consequence. T and U are cost functions,
    not realizations of SAT algorithms. We charge the actual adaptive run. -/
theorem twoClockBound {a b : ℕ} (hb : 0 < b) (gap : a*a < 2*(b*b))
    {T U : ℕ → ℕ} (h : Rates.Clock a b T) (g : Rates.Clock a b U)
    (e : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ tab : Table n,
      let s := Rates.threshold n
      let fees := Rates.bill (fun u => U (T u)) (search (circuits n s) tab)
      ∃ r : ℕ, r^3 ≤ n^2 ∧ 2^n * (n+s+2)^e + fees ≤ 2^n * 2^r := by
  obtain ⟨k,searchOK⟩ := shortOracleMCSP
  obtain ⟨A,p⟩ := Rates.planTime (Nat.mul_pos hb hb) gap (Rates.compose h g) k 1 (by decide)
  obtain ⟨B,q⟩ := Rates.ordinary e
  refine ⟨max A B,?_⟩
  intro n hn tab
  obtain ⟨_,hc,safe,_,le⟩ := searchOK n (Rates.threshold n) tab
  have a' : callLimit n (Rates.threshold n) ≤ (n+Rates.threshold n+2)^k := by omega
  have b' : Stack.maxBits n (Rates.threshold n) ≤ (n+Rates.threshold n+2)^k := by omega
  rw [driverEq] at hc
  have res := p n (by omega) _ safe (hc.trans a') b'
  rw [pow_one] at res
  obtain ⟨r,rh,c⟩ := q n (by omega)
  exact ⟨r,rh,(Nat.add_le_add_left res _).trans c⟩

/-- A proper hypothesis encodes every bit already consumed. A rejecting
    state rules out a circuit even for the given completion of the prefix. -/
theorem jointPrefix (n s : ℕ) (tab : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let C := circuits n s
    let L := codeLen n s
    let r := Horizon.prefixState n s tab i
    let B := Horizon.register n L
    B.get (B.put r.1) = r.1 ∧ r.2 ≤ Horizon.total n L ∧
    (∀ a, r.1 = some a → a.log.length ≤ 2*L ∧ C.valid a.code = true ∧
      ∀ x : Addr n, x.val < i → C.eval a.code x = tab x) ∧
    (r.1 = none → IsCircuitAnswer s tab none) := by
  obtain ⟨h,b,_⟩ := Horizon.prefixFacts n s tab i hi
  refine ⟨Horizon.storeExact _ _ h,b,?_,?_⟩
  · intro a ha
    rw [ha] at h
    change Horizon.Live _ _ _ a at h
    exact ⟨Horizon.depth _ _ h,((Bool.and_eq_true _ _).mp h.member).1,h.exactPast⟩
  · intro r
    rw [r] at h
    rintro ⟨g,hg,e⟩
    apply h
    refine ⟨pack n s g,?_⟩
    simp only [Solves,circuits,coverage g hg]
    exact ⟨hg,e⟩

/-- Joint MCSP-135/136 theorem. The word machine is fixed for all input
    lengths and all circuits. The raw input fold uses only the stored bank,
    a cursor and an observational reply counter between input bits. -/
theorem quadraticMCSP :
    (∀ w : List Bool, Stack.fixedLanguage w = true ↔
      ∃ p : Word w.length, ∀ y : Word w.length,
        let z := w.foldl (Stack.transition p y) Stack.Reader.start
        Stack.Run p y w z w.length ∧ Stack.readerSafe w.length z ∧ Stack.verdict z = true) ∧
    ∃ e : ℕ, ∀ n s (tab : Table n),
      let L := codeLen n s
      let Q := Horizon.total n L
      let A := Horizon.bitsLimit n s
      let O := Stack.fixedLanguage
      let P := Horizon.scan (circuits n s) tab (2^n)
      let r := Horizon.prefixState n s tab (2^n)
      let W := Horizon.traffic O P
      Horizon.execute n s O (List.ofFn tab) = some (Horizon.answer r.1,r.2) ∧
      IsCircuitAnswer s tab (Horizon.answer r.1) ∧
      r.2 ≤ Q ∧ Q ≤ 10*L^2+14*L+5 ∧ Q ≤ 14*L^2 ∧
      Horizon.SafePath O P ∧ W ≤ r.2*A ∧
      Horizon.Trace O (.ready P) (2*W+3*r.2) r.2 (.ready (.done r.1)) ∧
      Q + A + (2*A+3)*Q + Horizon.payload n L + n + 2 ≤ (n+s+2)^e := by
  obtain ⟨e,hp⟩ := Horizon.jointPoly
  refine ⟨Horizon.twoBlocks,e,?_⟩
  intro n s tab
  obtain ⟨h,b,o⟩ := Horizon.prefixFacts n s tab (2^n) le_rfl
  obtain ⟨t,trace⟩ := Horizon.channel Stack.fixedLanguage _ o
  refine ⟨Horizon.rawStream n s tab,?_,b,Horizon.queryBound n _,
    Horizon.quadratic _ _ (Horizon.minCode n s),o,t,trace,hp n s⟩
  have ok := Horizon.exactResult _ _ h
  generalize he : Horizon.answer (Horizon.prefixState n s tab (2^n)).1 = a at ok ⊢
  cases a with
  | some w => exact ok
  | none =>
    rintro ⟨g,hg,v⟩
    apply ok
    refine ⟨pack n s g,?_⟩
    simp only [Solves,circuits,coverage g hg]
    exact ⟨hg,v⟩


/-- Same calls, same raw stream and an answer checked by the MCSP-135 parser.
    This includes both directions of agreement on existence of a circuit. -/
theorem jointMCSP135 (n s : ℕ) (tab : Table n) :
    let L₅ := Format135.size n s
    let L₆ := codeLen n s
    let O := Stack.fixedLanguage
    let run := Horizon.execute n s O (List.ofFn tab)
    (∃ a q, run = some (a,q) ∧ IsCircuitAnswer s tab a ∧
      Format135.run135 n s O (List.ofFn tab) =
        some (a.map (Format135.exportCode n s),q) ∧
      Format135.Correct135 s tab (a.map (Format135.exportCode n s)) ∧
      q ≤ 14*L₆^2 ∧ q ≤ 56*L₅^2) ∧
    ((∃ c, Format135.Realizes s tab c) ↔
        ∃ g : Net s, legal n g = true ∧ ∀ x, computes g x = tab x) := by
  obtain ⟨_,h⟩ := quadraticMCSP.2
  obtain ⟨r,a,b,_,q,_⟩ := h n s tab
  refine ⟨⟨_,_,r,a,?_,?_,b.trans q,b.trans (Format135.queryLimit n s)⟩,?_⟩
  · rw [Format135.run135,r]; rfl
  · generalize he : Horizon.answer (Horizon.prefixState n s tab (2^n)).1 = ans at a ⊢
    cases ans with
    | some w => exact Format135.forward (parse n s w) a.1 tab a.2
    | none =>
      rintro ⟨c,hc⟩
      exact a (Format135.backward c tab hc)
  · constructor
    · rintro ⟨c,hc⟩
      exact Format135.backward c tab hc
    · rintro ⟨g,valid,e⟩
      exact ⟨Format135.serialize n g,(Format135.forward g valid tab e).2⟩


/-- The compact wire agrees with the unrolled verifier on all reached choices.
    The oracle receives only data. Its two blocks run the same stack program. -/
theorem compactMCSP (n s : ℕ) (tab : Table n) :
    let L := codeLen n s
    let r := Short.state n s tab (2^n)
    let p := Horizon.scan (circuits n s) tab (2^n)
    Short.execute n s Short.language (List.ofFn tab) = some (Horizon.answer r.1,r.2) ∧
    IsCircuitAnswer s tab (Horizon.answer r.1) ∧
    Format135.Correct135 s tab ((Horizon.answer r.1).map (Format135.exportCode n s)) ∧
    r.2 ≤ Horizon.total n L ∧ Horizon.total n L ≤ 10*L^2+14*L+5 ∧
    Only (Short.bit n s) Horizon.Shape p ∧ Short.traffic p = r.2 * Short.size n s ∧
    Short.size n s = (2*L+1)*(n+2)+4*L+3*n+s+8 ∧
    (n ≤ L → Short.size n s ≤ 7*L^2 ∧
      Short.aLen n s + Short.bLen n s ≤ 53600*((L+1)*Horizon.lg n L)^2) ∧
    (∀ q : Horizon.Task n L, Horizon.Shape q →
      (Short.emit q).length = Short.size n s ∧
      (Short.program (Short.norm q)).length ≤ Horizon.programLimit n s ∧
      (Short.language (Short.emit q) = true ↔ ∃ p : Word (Short.aLen n s),
       ∀ y : Word (Short.bLen n s),
         Stack.runBit (Fin.append p y) (Short.program (Short.norm q)) = true)) := by
  obtain ⟨a,_,b,c,_,o,t⟩ := Short.streaming n s tab
  have eq : Short.state n s tab (2^n) = Horizon.prefixState n s tab (2^n) :=
    (Short.shortScan _ _ _ _ le_rfl).1
  obtain ⟨⟨v,k,r,ok,_,out,_⟩,_⟩ := jointMCSP135 n s tab
  rw [Horizon.rawStream,← eq] at r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj r)
  exact ⟨a,ok,out,b,c,o,t,Short.sizeEq _ _,fun h =>
    ⟨Short.quadraticLength h,Short.nearQuadratic h⟩,Short.matrix⟩

/-- Minimax teacher complexity. Lower bounds allow any proposal table and
    any target-independent auxiliary replies. The upper bound also handles
    unrealizable tables. -/
theorem optimalLF (n s : ℕ) :
    let L := codeLen n s
    let C := circuits n s
    let O := Short.bit n s
    (∀ f, let r := Ordered.run O f (Ordered.learner C)
          Ordered.Proper C O f (Ordered.learner C) ∧ Correct C f r.out ∧
          r.teacher ≤ 2*L+1 ∧ r.bits ≤ Horizon.total n L ∧ Horizon.total n L ≤ 14*L^2) ∧
    (Network.Regime n s → ∀ (B : Horizon.Task n L → Bool) (p : Ordered.Tree n L),
      (∀ f, Ordered.Real C f → Correct C f (Ordered.run B f p).out) →
      ∃ f, Ordered.Real C f ∧ L ≤ 256*(Ordered.run B f p).teacher) :=
  ⟨Short.learning n s,fun h => Ordered.circuitLower h⟩
end Sparse
