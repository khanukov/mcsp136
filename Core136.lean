import Std
namespace MCSP

-- Gap answers need not be monotone.
structure Gap (m : Nat) (g : Nat → Bool) : Prop where
  large : ∀ t, t ≤ m → g t = true
  small : ∀ t, 16*m ≤ 15*t → g t = false

def bisect (g : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k+1, a, b =>
    let c := (a+b)/2
    if g c then bisect g k c b else bisect g k a c

theorem bracket {g : Nat → Bool} (k a b : Nat) (ha : g a = true)
    (hb : g b = false) (h : a < b) (w : b ≤ a + 2^k) :
    g (bisect g k a b) = true ∧ g (bisect g k a b + 1) = false := by
  induction k generalizing a b with
  | zero =>
    simp only [Nat.pow_zero] at w
    have e : a+1=b := by omega
    simp [bisect, e, ha, hb]
  | succ k ih =>
    rw [Nat.pow_succ] at w
    by_cases e : b = a+1
    · subst b
      have eq : (a+(a+1))/2=a := by omega
      simp only [bisect, eq, ha, if_true]
      exact ih _ _ ha hb h (by have := Nat.two_pow_pos k; omega)
    · simp only [bisect]
      split
      · exact ih _ _ ‹_› hb (by omega) (by omega)
      · exact ih _ _ ha (by simp_all) (by omega) (by omega)

theorem estimate {m L : Nat} {g : Nat → Bool} (hg : Gap m g)
    (hm : 0 < m) (bound : m ≤ 2^L) (endpt : g (2^L+1) = false) :
    let u := bisect g L 1 (2^L+1)
    m ≤ u ∧ 15*u < 16*m := by
  have p := bracket L 1 (2^L+1) (hg.large 1 hm) endpt (by omega) (by omega)
  dsimp
  constructor
  · apply Nat.le_of_not_gt
    intro e
    have := hg.large _ e
    simp_all
  · apply Nat.lt_of_not_ge
    intro e
    have := hg.small _ e
    simp_all

theorem margins (m u a : Nat) (lo : m ≤ u) (hi : 15*u < 16*m) :
    (16*a ≤ 9*m → 16*a ≤ 15*((3*u+4)/5)) ∧
    (a < (3*u+4)/5 → 25*a < 16*m) := by omega

theorem powerGap : 128 * 15^80 < (16:Nat)^80 := by decide

-- Trace of nonempty updates only.
inductive Path : Nat → Nat → Nat → Prop
  | stop (m) (h : 0 < m) : Path m 0 m
  | step {m a j z} (shrink : 25*a < 16*m) (rest : Path a j z) :
      Path m (j+1) z

theorem budget (L : Nat) {m j z : Nat} (p : Path m j z) (b : m ≤ 2^L) :
    j ≤ 2*L := by
  induction L generalizing m j with
  | zero =>
    simp at b
    cases p with
    | stop => omega
    | step h r => cases r <;> omega
  | succ L ih =>
    rw [Nat.pow_succ] at b
    cases p with
    | stop => omega
    | step h r =>
      cases r with
      | stop => omega
      | step h' r' =>
        have := ih r' (by omega)
        omega

-- An executable streaming transducer. Symbols are indexed by their arrival time.
abbrev Hyp := Nat → Bool
structure State (C : Type) where
  live : List C
  clock : Nat
  log : List (Nat × Bool × Hyp)

variable {C : Type} (eval : C → Hyp) (pick : List C → Hyp)

def advance (s : State C) (b : Bool) : State C :=
  if pick s.live s.clock = b then {s with clock := s.clock+1}
  else ⟨s.live.filter (fun c => eval c s.clock == b), s.clock+1,
    (s.clock,b,pick s.live)::s.log⟩

def decode (h : Hyp) : List (Nat × Bool × Hyp) → Hyp
  | [], i => h i
  | (t,b,old)::xs, i =>
    if i < t then decode old xs i else if i = t then b else h i

def readBack (s : State C) := decode (pick s.live) s.log

def Past (s : State C) := ∀ e ∈ s.log, e.1 < s.clock

theorem fresh (s : State C) (hp : Past s) :
    readBack pick s s.clock = pick s.live s.clock := by
  cases s with
  | mk v t xs =>
    simp only [Past, readBack] at *
    cases xs with
    | nil => rfl
    | cons e tail =>
      have h := hp e (by simp)
      simp [decode, Nat.not_lt_of_ge (Nat.le_of_lt h), Nat.ne_of_gt h]

theorem nextBit (s : State C) (b : Bool) (i : Nat) (hp : Past s) (hi : i ≤ s.clock) :
    readBack pick (advance eval pick s b) i =
      if i < s.clock then readBack pick s i else b := by
  by_cases h : i < s.clock
  · simp [advance, readBack, h] <;> split <;> simp [decode, h]
  · have e : i = s.clock := by omega
    subst i
    have hh := fresh pick s hp
    unfold readBack at hh
    by_cases q : pick s.live s.clock = b <;> simp [advance, readBack, q, decode, hh]

def run (s : State C) (f : Hyp) : Nat → State C
  | 0 => s
  | k+1 =>
    let r := run s f k
    advance eval pick r (f r.clock)

def start (v : List C) : State C := ⟨v,0,[]⟩

theorem clockEq (v : List C) (f : Hyp) (k : Nat) :
    (run eval pick (start v) f k).clock = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, advance]; split <;> simp [ih]

theorem pastRun (v : List C) (f : Hyp) (k : Nat) :
    Past (run eval pick (start v) f k) := by
  induction k with
  | zero => simp [Past, run, start]
  | succ k ih =>
    simp only [run, advance]
    split
    · exact fun e he => Nat.lt_succ_of_lt (ih e he)
    · intro e he
      rcases List.mem_cons.mp he with h | h
      · subst e; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih e h)

theorem replay (v : List C) (f : Hyp) (k i : Nat) (hi : i < k) :
    readBack pick (run eval pick (start v) f k) i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [run]
    rw [nextBit eval pick _ _ _ (pastRun eval pick v f k) (by rw [clockEq]; omega), clockEq]
    split
    · exact ih (by omega)
    · congr 1; omega

theorem exactSearch (v : List C) (f : Hyp) (n : Nat) (c : C) :
    (c ∈ v ∧ ∀ i : Fin (2^n), eval c i.val =
      readBack pick (run eval pick (start v) f (2^n)) i.val) ↔
    (c ∈ v ∧ ∀ i : Fin (2^n), eval c i.val = f i.val) := by
  simp only [replay eval pick v f (2^n) _ (Fin.isLt _)]

theorem survives (s : State C) (f : Hyp) (k : Nat) (c : C)
    (mem : c ∈ s.live) (ok : ∀ i, eval c i = f i) :
    c ∈ (run eval pick s f k).live := by
  induction k with
  | zero => exact mem
  | succ k ih =>
    simp only [run, advance]
    split <;> simp [ih, ok]

theorem extendPath {m j z a : Nat} (p : Path m j z)
    (ha : 0 < a) (drop : 25*a < 16*z) : Path m (j+1) a := by
  induction p with
  | stop => exact .step drop (.stop a ha)
  | step h _ ih => exact .step h (ih drop)

-- Contract for a synthesized predictor, required only on nonempty lists.
def Balanced (N : Nat) : Prop :=
  ∀ (v : List C) (i : Nat) (b : Bool), i < N → 0 < v.length →
    pick v i ≠ b → 25*(v.filter (fun c => eval c i == b)).length < 16*v.length

theorem traceBound {N : Nat} (bal : Balanced eval pick N) (v : List C)
    (f : Hyp) (k : Nat) (le : k ≤ N)
    (pos : 0 < (run eval pick (start v) f k).live.length) :
    Path v.length (run eval pick (start v) f k).log.length
      (run eval pick (start v) f k).live.length := by
  induction k with
  | zero => exact .stop _ pos
  | succ k ih =>
    simp only [run, advance] at pos ⊢
    split at pos <;> rename_i h
    · rw [if_pos h]
      exact ih (by omega) pos
    · rw [if_neg h]
      let s := run eval pick (start v) f k
      have hp : 0 < s.live.length :=
        Nat.lt_of_lt_of_le pos (List.length_filter_le _ _)
      exact extendPath (ih (by omega) hp) pos
        (bal s.live s.clock (f s.clock) (by unfold s; rw [clockEq]; omega) hp h)

theorem logBound {N L : Nat} (bal : Balanced eval pick N) (v : List C)
    (f : Hyp) (len : v.length ≤ 2^L)
    (pos : 0 < (run eval pick (start v) f N).live.length) :
    (run eval pick (start v) f N).log.length ≤ 2*L :=
  budget L (traceBound eval pick bal v f N (Nat.le_refl _) pos) len

-- General prefix recovery, for any total test of existential extensions.
def fixBits (ask : List Bool → Bool) : Nat → List Bool → List Bool
  | 0, p => p
  | k+1, p => fixBits ask k (p ++ [!(ask (p ++ [false]))])

theorem recover (P : List Bool → Prop) (ask : List Bool → Bool)
    (spec : ∀ p, ask p = true ↔ ∃ t, P (p ++ t))
    (L : Nat) (size : ∀ x, P x → x.length = L)
    (k : Nat) (p : List Bool) (len : p.length+k=L)
    (ok : ∃ t, P (p ++ t)) : P (fixBits ask k p) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨t,ht⟩ := ok
    have := size _ ht
    simp at this
    have e : t.length = 0 := by omega
    simp_all [fixBits]
  | succ k ih =>
    rw [fixBits]
    apply ih _ (by simp; omega)
    cases h : ask (p ++ [false]) with
    | true => simpa using (spec _).mp h
    | false =>
      obtain ⟨t,ht⟩ := ok
      have := size _ ht
      cases t with
      | nil => simp at this; omega
      | cons a t =>
        cases a with
        | false =>
          have eq := (spec (p ++ [false])).mpr ⟨t, by simpa using ht⟩
          simp [h] at eq
        | true => exact ⟨t, by simpa using ht⟩

-- Gap semantics on the family indexed by addresses. The test can
-- depend on the particular representation of the list.
structure FamilyTest {A : Type} (N M : Nat) (count : A → Nat → Nat)
    (bad : A → Bool) : Prop where
  large : ∀ l i, i < N → M ≤ count l i → bad l = true
  small : ∀ l, (∀ i, i < N → 16*count l i ≤ 15*M) → bad l = false

theorem listExists {A : Type} {N u m : Nat} {count : A → Nat → Nat}
    {bad : A → Bool} (lo : m ≤ u) (hi : 15*u < 16*m)
    (test : FamilyTest N ((3*u+4)/5) count bad)
    (sample : ∃ l, ∀ i, i < N → 16*count l i ≤ 9*m) :
    ∃ l, bad l = false := by
  obtain ⟨l,h⟩ := sample
  exact ⟨l, test.small l fun i e => (margins m u _ lo hi).1 (h i e)⟩

def dissent (v : List C) (h : Hyp) (i : Nat) :=
  (v.filter (fun c => eval c i == !(h i))).length

theorem certified {N : Nat}
    (cert : ∀ v : List C, 0 < v.length →
      ∃ u, v.length ≤ u ∧ 15*u < 16*v.length ∧
      ∃ bad : Hyp → Bool,
        FamilyTest N ((3*u+4)/5) (dissent eval v) bad ∧ bad (pick v) = false) :
    Balanced eval pick N := by
  intro v i b hi hp h
  obtain ⟨u,lo,hu,bad,t,ok⟩ := cert v hp
  have d : dissent eval v (pick v) i < (3*u+4)/5 := by
    apply Nat.lt_of_not_ge
    intro he
    have := t.large _ _ hi he
    simp_all
  have eb : b = !(pick v i) := by cases b <;> cases he : pick v i <;> simp_all
  rw [eb]
  exact (margins _ _ _ lo hu).2 d

-- Logical shape only, independent of witness lengths and cost.
theorem mergeBlocks {A T U : Type} (valid : A → Prop) (R : A → T → U → Prop) :
    (∃ l, valid l ∧ ¬ (∀ t, ∃ u, R l t u)) ↔
    (∃ p : A × T, valid p.1 ∧ ∀ u, ¬ R p.1 p.2 u) := by
  constructor
  · rintro ⟨l,h,hn⟩
    obtain ⟨t,e⟩ := Classical.not_forall.mp hn
    exact ⟨(l,t),h,fun u hu => e ⟨u,hu⟩⟩
  · rintro ⟨⟨l,t⟩,h,e⟩
    refine ⟨l,h,fun a => ?_⟩
    obtain ⟨u,hu⟩ := a t
    exact e u hu

theorem keepsPrefix (s : State C) (f : Hyp) (k : Nat) (c : C)
    (mem : c ∈ s.live) (ok : ∀ i < s.clock+k, eval c i = f i) :
    c ∈ (run eval pick s f k).live := by
  have clk (j : Nat) : (run eval pick s f j).clock = s.clock+j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [run, advance]; split <;> simp [ih, Nat.add_assoc]
  induction k with
  | zero => exact mem
  | succ k ih =>
    have old := ih (fun i h => ok i (by omega))
    simp only [run, advance]
    split
    · exact old
    · exact List.mem_filter.mpr ⟨old,beq_iff_eq.mpr (ok _ (by rw [clk]; omega))⟩

theorem emptyReject (v : List C) (f : Hyp) (k N : Nat) (h : k ≤ N)
    (empty : (run eval pick (start v) f k).live = []) :
    ¬ ∃ c ∈ v, ∀ i < N, eval c i = f i := by
  rintro ⟨c,mem,ok⟩
  have hm := keepsPrefix eval pick (start v) f k c mem
    (fun i hi => ok i (by simp [start] at hi; omega))
  simp [empty] at hm

def calls (j L K : Nat) (terminal : Bool) :=
  (j+1)*(1+L+K*L)+1+(if terminal then 0 else L)

theorem callsBound {j L K : Nat} (hj : j ≤ 2*L) (terminal : Bool) :
    calls j L K terminal ≤ (2*L+1)*(1+L+K*L)+1+L := by
  have : (j+1)*(1+L+K*L) ≤ (2*L+1)*(1+L+K*L) := Nat.mul_le_mul_right (1+L+K*L) (Nat.succ_le_succ hj)
  unfold calls
  split <;> omega
end MCSP
