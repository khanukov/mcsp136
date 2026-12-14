import Proof136.Isolation

namespace Sparse
/-- A program can only inspect a reply bit. Count requests in the interpreter. -/
inductive Plan (Q A : Type)
  | done : A → Plan Q A
  | ask : Q → (Bool → Plan Q A) → Plan Q A

variable {Q A B : Type}
def Plan.thenDo (p : Plan Q A) (k : A → Plan Q B) : Plan Q B :=
  match p with
  | .done a => k a
  | .ask q f => .ask q (fun b => (f b).thenDo k)

def play (O : Q → Bool) : Plan Q A → A × ℕ
  | .done a => (a,0)
  | .ask u f => let r := play O (f (O u)); (r.1, r.2+1)

theorem chain (O : Q → Bool) (p : Plan Q A) (k : A → Plan Q B)
    {a b i j} (e : play O p = (a,i)) (d : play O (k a) = (b,j)) :
    play O (p.thenDo k) = (b,i+j) := by
  induction p generalizing i with
  | done x => simp [play] at e; obtain ⟨rfl,rfl⟩ := e; simpa [Plan.thenDo] using d
  | ask u f ih =>
    rw [play] at e
    generalize h : play O (f (O u)) = p' at e
    obtain ⟨x,c⟩ := p'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [Plan.thenDo, play, ih _ h, Nat.add_right_comm]

variable {I : Type} [DecidableEq I]
def Extends (r : List I) (v w : I → Bool) := ∀ j, j ∉ r → w j = v j

def fill (test : List I → (I → Bool) → Q) : List I → (I → Bool) → Plan Q (I → Bool)
  | [], v => .done v
  | j::r, v => .ask (test r (Function.update v j false))
      (fun b => fill test r (Function.update v j (!b)))

theorem fillSpec (O : Q → Bool) (test : List I → (I → Bool) → Q)
    (P : (I → Bool) → Prop)
    (spec : ∀ r v, O (test r v) = true ↔ ∃ w, Extends r v w ∧ P w)
    (r : List I) (v : I → Bool) (ok : ∃ w, Extends r v w ∧ P w) :
    ∃ w, P w ∧ play O (fill test r v) = (w,r.length) := by
  induction r generalizing v with
  | nil =>
    obtain ⟨w,h,hp⟩ := ok
    have : w = v := funext fun i => h i (by simp)
    subst w; exact ⟨v,hp,rfl⟩
  | cons j r ih =>
    let b := O (test r (Function.update v j false))
    have step : ∃ w, Extends r (Function.update v j (!b)) w ∧ P w := by
      cases e : b with
      | true => exact (spec _ _).mp e
      | false =>
        obtain ⟨w,h,hp⟩ := ok
        have ext : Extends r (Function.update v j (w j)) w := by
          intro i hi
          by_cases he : i = j
          · subst i; simp
          · rw [Function.update_of_ne he]; exact h _ (by simp [he,hi])
        cases a : w j with
        | true => rw [a] at ext; exact ⟨w,ext,hp⟩
        | false =>
          rw [a] at ext
          have eq : b = true := (spec _ _).mpr ⟨w,ext,hp⟩
          simp [e] at eq
    obtain ⟨w,hp,h⟩ := ih _ step
    refine ⟨w,hp,?_⟩
    unfold b at h
    simp only [fill,play,h,List.length_cons]

class OrderBits (I : Type) [Fintype I] where
  indices : List I
  allMem : ∀ i : I, i ∈ indices
  size : indices.length = Fintype.card I

instance (k : ℕ) : OrderBits (Fin k) where
  indices := List.finRange k
  allMem := by simp
  size := by simp

instance (k t : ℕ) : OrderBits (Fin k × Fin t) where
  indices := (List.finRange k).product (List.finRange t)
  allMem := by simp
  size := by
    have h (xs : List (Fin k)) : (xs.product (List.finRange t)).length = xs.length*t := by
      induction xs with
      | nil => simp [List.product]
      | cons x xs ih => simp [List.product, Nat.add_mul] at *; omega
    rw [h]; simp [Fintype.card_prod]

def extract [Fintype I] [OrderBits I] (test : List I → (I → Bool) → Q) :=
  fill test (OrderBits.indices (I := I)) (fun _ => false)

theorem extractSpec [Fintype I] [OrderBits I] (O : Q → Bool) (test : List I → (I → Bool) → Q)
    (P : (I → Bool) → Prop)
    (spec : ∀ r v, O (test r v) = true ↔ ∃ w, Extends r v w ∧ P w)
    (ok : ∃ w, P w) :
    ∃ w, P w ∧ play O (extract test) = (w,Fintype.card I) := by
  obtain ⟨w,h⟩ := ok
  simpa [extract, OrderBits.size] using fillSpec O test P spec (OrderBits.indices (I := I)) (fun _ => false)
    ⟨w,fun i hi => False.elim (hi (OrderBits.allMem _)),h⟩

def cut (test : ℕ → Q) : ℕ → ℕ → ℕ → Plan Q ℕ
  | 0, a, _ => .done a
  | k+1, a, b =>
    let c := (a+b)/2
    .ask (test c) fun small => if small then cut test k a c else cut test k c b

theorem cutSpec (O : Q → Bool) (test : ℕ → Q) (m : ℕ)
    (large : ∀ c, c ≤ m → O (test c) = false)
    (small : ∀ c, 0 < c → 16*m ≤ 15*c → O (test c) = true)
    (k a b : ℕ) (pos : 0 < a) (lo : O (test a) = false) (hi : O (test b) = true)
    (hab : a < b) (w : b ≤ a + 2^k) :
    ∃ u, m ≤ u ∧ 15*u < 16*m ∧ play O (cut test k a b) = (u,k) := by
  induction k generalizing a b with
  | zero =>
    simp at w
    refine ⟨a,?_,?_,rfl⟩
    · by_contra! h; have := large b (by omega); simp_all
    · by_contra! h
      have := small a (by omega) h; simp_all
  | succ k ih =>
    rw [pow_succ] at w
    cases e : O (test ((a+b)/2)) with
    | true =>
      have ne : (a+b)/2 ≠ a := by intro eq; rw [eq,lo] at e; contradiction
      obtain ⟨u,l,h,q⟩ := ih _ _ pos lo e (by omega) (by omega)
      exact ⟨u,l,h,by simp [cut,play,e,q]⟩
    | false =>
      obtain ⟨u,l,h,q⟩ := ih _ _ (by omega) e hi (by omega) (by omega)
      exact ⟨u,l,h,by simp [cut,play,e,q]⟩
end Sparse
