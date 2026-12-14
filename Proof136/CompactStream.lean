import Proof136.Compact
import Proof136.Ordered
namespace Sparse.Short
open Horizon
variable {n s : ℕ}
def runOne (n s : ℕ) (O : Language) (k : ℕ)
    (p : BatchPlan n s (Option (Horizon.Active n (codeLen n s)))) : Bank n s × ℕ :=
  let r := play ((fun q => O (emit q))) p
  ((register n _).put r.1,k+r.2)

def init (n s : ℕ) (O : Language) : Cursor n s :=
  (0,runOne n s O 0 (Horizon.install (blank n (codeLen n s))))

def feed (n s : ℕ) (O : Language) (v : Cursor n s) (b : Bool) : Cursor n s :=
  if h : v.1 < 2^n then
    let m := (register n _).get v.2.1
    (v.1+1,runOne n s O v.2.2 (Horizon.update (circuits n s) ⟨v.1,h⟩ b m))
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

def state (n s : ℕ) (f : Table n) (i : ℕ) :=
  play (bit n s) (Horizon.scan (circuits n s) f i)

theorem inv (n s : ℕ) (f : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    Horizon.Inv (circuits n s) f i (state n s f i).1 := by
  unfold state
  rw [(shortScan n s f i hi).1]
  exact (prefixFacts n s f i hi).1

theorem nextPrefix (n s : ℕ) (f : Table n) (i : ℕ) (hi : i < 2^n) :
    let r := state n s f i
    let p := Horizon.update (circuits n s) ⟨i,hi⟩ (f ⟨i,hi⟩) r.1
    let v := play (bit n s) p
    state n s f (i+1) = (v.1,r.2+v.2) := by
  unfold state
  rw [Horizon.scan,dif_pos hi]
  exact chain _ _ _ (Prod.eta _).symm (Prod.eta _).symm

theorem prefixStream (n s : ℕ) (f : Table n) (i : ℕ) (hi : i ≤ 2^n) :
    let r := state n s f i
    (List.ofFn (fun j : Fin i => f (j.castLE hi))).foldl
      (feed n s language) (init n s language) = (i,(register n _).put r.1,r.2) := by
  induction i with
  | zero =>
    simp only [bit,List.ofFn_zero,List.foldl_nil,init,runOne,state,Horizon.scan,Nat.zero_add]
    rfl
  | succ i ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h := ih (Nat.le_of_lt hi)
    change feed n s language
      ((List.ofFn (fun j : Fin i => f (j.castLE (Nat.le_of_lt hi)))).foldl
        (feed n s language) (init n s language)) _ = _
    rw [h,feed,nextPrefix n s f i hi]
    simp only [dif_pos (show i < 2^n from hi),runOne]
    rw [storeExact _ _ (inv n s f i (Nat.le_of_lt hi))]
    rfl

theorem rawStream (n s : ℕ) (f : Table n) :
    let r := state n s f (2^n)
    execute n s language (List.ofFn f) = some (answer r.1,r.2) := by
  have h := prefixStream n s f (2^n) le_rfl
  change (List.ofFn f).foldl (feed n s language) (init n s language) = _ at h
  unfold execute
  rw [h]
  simp only [if_true,storeExact _ _ (inv n s f (2^n) le_rfl)]


def traffic {A : Type} : BatchPlan n s A → ℕ
  | .done _ => 0
  | .ask q k => (emit q).length + traffic (k (bit n s q))

theorem trafficEq {A : Type} (p : BatchPlan n s A) :
    traffic p = (play (bit n s) p).2 * size n s := by
  induction p with
  | done => simp [traffic,play]
  | ask q k ih => simp only [traffic,play,sent,ih,Nat.succ_mul]; omega

theorem streaming (n s : ℕ) (f : Table n) :
    let r := state n s f (2^n)
    let L := codeLen n s
    let p := Horizon.scan (circuits n s) f (2^n)
    execute n s language (List.ofFn f) = some (answer r.1,r.2) ∧
      Correct (circuits n s) f (answer r.1) ∧
      r.2 ≤ total n L ∧ total n L ≤ 10*L^2+14*L+5 ∧ total n L ≤ 14*L^2 ∧
      Only (bit n s) Shape p ∧ traffic p = r.2 * size n s := by
  refine ⟨rawStream _ _ _,exactResult _ _ (inv _ _ _ _ le_rfl),?_,queryBound _ _,
    quadratic _ _ (minCode _ _),(shortScan _ _ _ _ le_rfl).2,trafficEq _⟩
  unfold state
  rw [(shortScan _ _ _ _ le_rfl).1]
  exact (prefixFacts _ _ _ _ le_rfl).2.1

theorem simulate (f : Table n) (p : Ordered.Tree n (codeLen n s))
    (h : Ordered.Proper (circuits n s) (judge (circuits n s)) f p) :
    Ordered.run (bit n s) f p = Ordered.run (judge (circuits n s)) f p ∧
    Ordered.Proper (circuits n s) (bit n s) f p := by
  induction p with
  | done => exact ⟨rfl,trivial⟩
  | ask g k ih =>
    rw [Ordered.Proper] at h
    obtain ⟨e,a⟩ := ih _ h.2
    simp only [Ordered.run,Ordered.Proper,e]
    exact ⟨trivial,h.1,a⟩
  | batch p k ih =>
    rw [Ordered.Proper] at h
    obtain ⟨e,a⟩ := ih _ h.2
    obtain ⟨same,t⟩ := transport _ h.1
    simp only [Ordered.run,Ordered.Proper,same,e]
    exact ⟨trivial,t,a⟩

theorem learning (n s : ℕ) (f : Table n) :
    let D := circuits n s
    let L := codeLen n s
    let r := Ordered.run (bit n s) f (Ordered.learner D)
    Ordered.Proper D (bit n s) f (Ordered.learner D) ∧ Correct D f r.out ∧
      r.teacher ≤ 2*L+1 ∧ r.bits ≤ total n L ∧ total n L ≤ 14*L^2 := by
  obtain ⟨p,h,t,b,_⟩ := Ordered.orderedSearch (circuits n s) f (circuitSeparated _ _)
  obtain ⟨e,u⟩ := simulate _ _ p
  dsimp only
  rw [e]
  exact ⟨u,h,t,b,quadratic _ _ (minCode _ _)⟩
end Sparse.Short
