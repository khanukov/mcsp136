import Proof136.Channel

namespace Sparse.Horizon
open Stack
variable {n s : ℕ}

abbrev Bank (n s : ℕ) := Word (payload n (codeLen n s))
abbrev Cursor (n s : ℕ) := ℕ × Bank n s × ℕ

def runOne (n s : ℕ) (O : Language) (k : ℕ)
    (p : BatchPlan n s (Option (Active n (codeLen n s)))) : Bank n s × ℕ :=
  let r := play (useBit n s O) p
  ((register n _).put r.1,k+r.2)

def init (n s : ℕ) (O : Language) : Cursor n s :=
  (0,runOne n s O 0 (install (blank n (codeLen n s))))

def feed (n s : ℕ) (O : Language) (v : Cursor n s) (b : Bool) : Cursor n s :=
  if h : v.1 < 2^n then
    let m := (register n _).get v.2.1
    (v.1+1,runOne n s O v.2.2 (update (circuits n s) ⟨v.1,h⟩ b m))
  else (2^n+1,v.2)

def execute (n s : ℕ) (O : Language) (xs : List Bool) :
    Option (Option (Word (codeLen n s)) × ℕ) :=
  let v := xs.foldl (feed n s O) (init n s O)
  if v.1 = 2^n then some (answer ((register n _).get v.2.1),v.2.2) else none

theorem cursor (n s : ℕ) (O : Language) (xs : List Bool) :
    (xs.foldl (feed n s O) (init n s O)).1 = min xs.length (2^n+1) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,feed]
    simp only [ih,List.length_append,List.length_singleton]
    split <;> simp only <;> omega

theorem malformed (n s : ℕ) (O : Language) (xs : List Bool) :
    execute n s O xs = none ↔ xs.length ≠ 2^n := by
  unfold execute
  simp only [cursor]
  split <;> simp <;> omega

def prefixState (n s : ℕ) (f : Table n) (i : ℕ) :=
  play (useBit n s fixedLanguage) (scan (circuits n s) f i)

theorem prefixFacts (n s : ℕ) (f : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let r := prefixState n s f i
    Inv (circuits n s) f i r.1 ∧ r.2 ≤ total n (codeLen n s) ∧
    SafePath fixedLanguage (scan (circuits n s) f i) := by
  obtain ⟨m,k,e,h,b,o⟩ := scanSpec (circuits n s) f (circuitSeparated n s) i hi
  obtain ⟨u,v⟩ := runs _ o
  change Inv _ _ i (play (oracleBit n s) (scan (circuits n s) f i)).1 ∧
    (play (oracleBit n s) (scan (circuits n s) f i)).2 ≤ _ ∧ _
  rw [u,e]
  exact ⟨h,b.trans (totalBound _ _ h),v⟩

theorem initialBound (n s : ℕ) :
    (play (useBit n s fixedLanguage) (install (blank n (codeLen n s)))).2 ≤
      initialCost n (codeLen n s) := by
  obtain ⟨_,_,e,_,b,_,o⟩ := installSpec (circuits n s) (fun _ => false) _ (initial _ _)
  rw [show useBit n s fixedLanguage = oracleBit n s from rfl,(runs _ o).1,e]
  exact b

theorem localBound (n s : ℕ) (f : Table n) (x : Addr n) :
    let r := prefixState n s f x.val
    let p := update (circuits n s) x (f x) r.1
    (register n _).get ((register n _).put r.1) = r.1 ∧
    (play (useBit n s fixedLanguage) p).2 ≤ changeCost n (codeLen n s) ∧
    SafePath fixedLanguage p := by
  have inv := (prefixFacts n s f x.val x.isLt.le).1
  obtain ⟨m,k,e,_,b,_,o⟩ := updateSpec (circuits n s) f (circuitSeparated n s) x _ inv
  obtain ⟨u,v⟩ := runs _ o
  exact ⟨storeExact _ _ inv, by rw [show useBit n s fixedLanguage = oracleBit n s from rfl,u,e]; exact b,v⟩

theorem nextPrefix (n s : ℕ) (f : Table n) (i : ℕ) (hi : i < 2^n) :
    let r := prefixState n s f i
    let p := update (circuits n s) ⟨i,hi⟩ (f ⟨i,hi⟩) r.1
    let v := play (useBit n s fixedLanguage) p
    prefixState n s f (i+1) = (v.1,r.2+v.2) := by
  unfold prefixState
  rw [scan,dif_pos hi]
  exact chain _ _ _ (Prod.eta _).symm (Prod.eta _).symm

theorem prefixStream (n s : ℕ) (f : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let r := prefixState n s f i
    (List.ofFn (fun j : Fin i => f (j.castLE hi))).foldl
      (feed n s fixedLanguage) (init n s fixedLanguage) = (i,(register n _).put r.1,r.2) := by
  induction i with
  | zero =>
    simp only [List.ofFn_zero,List.foldl_nil,init,runOne,prefixState,scan,Nat.zero_add]
  | succ i ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h := ih (Nat.le_of_lt hi)
    change feed n s fixedLanguage
      ((List.ofFn (fun j : Fin i => f (j.castLE (Nat.le_of_lt hi)))).foldl
        (feed n s fixedLanguage) (init n s fixedLanguage)) _ = _
    rw [h,feed,nextPrefix n s f i hi]
    simp only [dif_pos (show i < 2^n from hi),runOne]
    rw [storeExact _ _ (prefixFacts n s f i (Nat.le_of_lt hi)).1]
    rfl

theorem rawStream (n s : ℕ) (f : Table n) :
    let r := prefixState n s f (2^n)
    execute n s fixedLanguage (List.ofFn f) = some (answer r.1,r.2) := by
  have h := prefixStream n s f (2^n) le_rfl
  change (List.ofFn f).foldl (feed n s fixedLanguage) (init n s fixedLanguage) = _ at h
  unfold execute
  rw [h]
  simp only [if_true,storeExact _ _ (prefixFacts n s f (2^n) le_rfl).1]

theorem circuitSize (n s : ℕ) : 0 < codeLen n s ∧ s ≤ codeLen n s := by
  have h : slots s ≤ codeLen n s :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold slots at h
  omega

theorem minCode (n s : ℕ) : 4 ≤ codeLen n s := by
  have a : 1 ≤ (n+s+2).log2 := by
    have := @Nat.lt_log2_self (n+s+2)
    by_contra! h
    rw [show (n+s+2).log2 = 0 by omega] at this
    omega
  exact Nat.mul_le_mul (show 2 ≤ slots s by unfold slots; omega)
    (show 2 ≤ width n s from Nat.succ_le_succ a)

theorem jointPoly :
    ∃ e : ℕ, ∀ n s,
      let L := codeLen n s
      let Q := total n L
      let A := bitsLimit n s
      Q + A + (2*A+3)*Q + payload n L + n + 2 ≤ (n+s+2)^e := by
  have z := plusPoly (timesPoly (constantPoly 2) bitsPoly) (constantPoly 3)
  exact plusPoly (plusPoly (plusPoly (plusPoly (plusPoly countPoly bitsPoly)
    (timesPoly z countPoly)) payloadPoly) nPoly) (constantPoly 2)

/-- The final verifier state is computed deterministically. The only
    assignments quantified in the decision predicate are p and y. -/
theorem twoBlocks (w : List Bool) :
    fixedLanguage w = true ↔ ∃ p : Word w.length, ∀ y : Word w.length,
      let z := w.foldl (transition p y) Reader.start
      Run p y w z w.length ∧ readerSafe w.length z ∧ verdict z = true := by
  rw [fixedLanguage,decide_eq_true_eq]
  apply exists_congr
  intro p
  apply forall_congr'
  intro y
  exact ⟨fun h => ⟨runExists p y w,readerBound p y w,h⟩,fun h => h.2.2⟩

end Sparse.Horizon
