import Proof136.Stream
import Proof136.Game
namespace Sparse
variable {Q A B : Type}
def Only (O : Q → Bool) (ok : Q → Prop) : Plan Q A → Prop
  | .done _ => True
  | .ask u k => ok u ∧ Only O ok (k (O u))

theorem seqOnly {O : Q → Bool} {ok : Q → Prop} (p : Plan Q A) (k : A → Plan Q B)
    (hp : Only O ok p) (hk : Only O ok (k (play O p).1)) :
    Only O ok (p.thenDo k) := by
  induction p with
  | done => exact hk
  | ask u f ih =>
    rw [Only] at hp
    exact ⟨hp.1, ih _ hp.2 hk⟩

variable {I : Type} [DecidableEq I] {O : Q → Bool} {ok : Q → Prop}
theorem fillOnly (test : List I → (I → Bool) → Q) (r : List I) (v : I → Bool)
    (h : ∀ (s : List I) w, s.length ≤ r.length → ok (test s w)) : Only O ok (fill test r v) := by
  induction r generalizing v with
  | nil => trivial
  | cons j r ih =>
    exact ⟨h r _ (by simp), ih _ (fun s w le => h s w (by simp; omega))⟩

theorem extractOnly [Fintype I] [OrderBits I] (test : List I → (I → Bool) → Q)
    (h : ∀ (s : List I) w, s.length ≤ Fintype.card I → ok (test s w)) : Only O ok (extract test) := by
  apply fillOnly
  simpa only [OrderBits.size] using h

theorem cutOnly (test : ℕ → Q) (k a b m : ℕ) (ab : a ≤ b) (bm : b ≤ m)
    (h : ∀ i ≤ m, ok (test i)) : Only O ok (cut test k a b) := by
  induction k generalizing a b with
  | zero => trivial
  | succ k ih =>
    rw [cut,Only]
    refine ⟨h _ (by omega),?_⟩
    split <;> apply ih <;> omega

variable {n L : ℕ}
def ValidSize : Request n L → Prop
  | .live l => l.length ≤ 2*L+1
  | .count l m => l.length ≤ 2*L+1 ∧ m ≤ 2^L+1
  | .synth l m r _ => l.length ≤ 2*L+1 ∧ m ≤ 2^L+1 ∧ r.length ≤ K n*L
  | .finalCode s r _ => s.log.length ≤ 2*L ∧ r.length ≤ L

variable (D : Instance n L) (f : Table n)
theorem installOnly (l : Log n L) (bound : l.length ≤ 2*L+1) :
    Only (oracle D) ValidSize (install l) := by
  apply seqOnly _ _ _ (by trivial)
  rw [rebuild,Only]
  refine ⟨bound,?_⟩
  split
  next e =>
    have hv : (space D l).Nonempty := by
      simpa [Yes,Finset.Nonempty] using (yes _ _).mp e
    apply seqOnly
    · exact cutOnly _ _ _ _ (2^L+1) (by simp) le_rfl (fun i hi => ⟨bound,hi⟩)
    obtain ⟨u,_,hi,rep⟩ := estimatePlan D l hv
    rw [rep]
    apply seqOnly _ _ _ (by trivial)
    apply extractOnly
    intro r v hr
    have cap : (space D l).card ≤ 2^L := by
      simpa [Fintype.card_fun] using Finset.card_le_univ (space D l)
    exact ⟨bound,show threshold u ≤ 2^L+1 by unfold threshold; omega,
      by simpa [Fintype.card_prod] using hr⟩
  · trivial

theorem scanOnly (k : ℕ) (le : k ≤ 2^n) :
    Only (oracle D) ValidSize (scan D f k) := by
  induction k with
  | zero => exact installOnly D [] (by simp)
  | succ k ih =>
    rw [scan,dif_pos (show k < 2^n from le)]
    apply seqOnly _ _ (ih (by omega))
    obtain ⟨s,t,e,a⟩ := scanInv D f k (by omega)
    rw [e]
    cases s with
    | none => trivial
    | some s =>
      simp only [update]
      split
      · trivial
      exact installOnly D _ (Nat.succ_le_succ (activeBound D f (s := s) (k := k) (t := t) a))

theorem searchOnly : Only (oracle D) ValidSize (search D f) := by
  apply seqOnly _ _ (scanOnly D f _ le_rfl)
  obtain ⟨s,t,e,a⟩ := scanInv D f _ le_rfl
  rw [e]
  cases s with
  | none => trivial
  | some s =>
    have b := activeBound D f (s := s) (k := 2^n) (t := t) a
    simp only [finish,Only]
    refine ⟨⟨b,by simp⟩,?_⟩
    split
    · apply seqOnly _ _ _ (by trivial)
      exact extractOnly _ (fun r v hr => ⟨b,by simpa using hr⟩)
    · trivial

def firstBits (n L : ℕ) :=
  L + (K n * L + ((L+1)*copies n L+2) * (copies n L * L) * rounds n L)
def secondBits (n L : ℕ) :=
  n + (L + (L*copies n L + L*copies n L*rounds n L))

theorem widths (u : Request n L) (h : ValidSize u) :
    Fintype.card (ProofBits u) ≤ 2^firstBits n L ∧
    Fintype.card (Challenge n L) = 2^secondBits n L := by
  have le : level u ≤ 2^L+1 := by cases u <;> simp [level,ValidSize] at * <;> omega
  constructor
  · simp only [ProofBits,Seeds,Idx,Word,Coord,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,ZMod.card]
    unfold firstBits
    rw [pow_add,pow_add, pow_mul 2 _ (rounds n L),pow_mul 2 _ (copies n L*L)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (seedWidth (n := n) _ le) _) _))
  · simp only [Challenge,Block,Word,Addr,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,secondBits,pow_add,pow_mul]

def reply (u : Request n L) : Bool :=
  decide (∃ p : ProofBits u, ∀ y : Challenge n L, matrix D u p y = true)

theorem reply_eq : reply D = oracle D := by
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [yes,reply,decide_eq_true_eq]
  exact gameSpec D u
end Sparse
