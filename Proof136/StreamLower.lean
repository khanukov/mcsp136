import Proof136.TeacherLower
import Proof136.CompactStream

namespace Sparse.Short
open Horizon
variable {n s L : ℕ} {A B : Type}

theorem compose (O : Horizon.Task n L → Bool) (p : Plan (Horizon.Task n L) A)
    (k : A → Plan (Horizon.Task n L) B) :
    play O (p.thenDo k) = ((play O (k (play O p).1)).1, (play O p).2+(play O (k (play O p).1)).2) :=
  chain _ _ _ (Prod.eta _).symm (Prod.eta _).symm

theorem fillPrice (O : Horizon.Task n L → Bool)
    (test : List (Fin L) → Word L → Horizon.Task n L) (l : List (Fin L)) (w : Word L) :
    (play O (fill test l w)).2 = l.length := by
  induction l generalizing w <;> simp [fill,play, *]

theorem installPrice (O : Horizon.Task n L → Bool) (p : Checkpoint n L)
    (h : (play O (Horizon.install p)).1 ≠ none) : L ≤ (play O (Horizon.install p)).2 := by
  simp only [Horizon.install,play] at h ⊢
  split
  · rw [compose]
    simp only [extract,compose,fillPrice,OrderBits.size,Fintype.card_fin]
    omega
  · rename_i e
    simp [e,play] at h

theorem probePrice (D : Instance n L) (O : Horizon.Task n L → Bool) (p : Checkpoint n L)
    (h : (play O (probe D p)).1 ≠ none) : L ≤ (play O (probe D p)).2 := by
  simp only [probe,play] at h ⊢
  split
  · rename_i e
    simp only [e,if_true,compose] at h ⊢
    have := installPrice O _ h
    omega
  · rename_i e
    simp [e,play] at h

theorem causal (f g : Table n) (i : ℕ) (h : Ordered.Agrees i f g) :
    state n s f i = state n s g i := by
  have eq : Horizon.scan (circuits n s) f i = Horizon.scan (circuits n s) g i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have old := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
      rw [Horizon.scan,Horizon.scan,old]
      split
      next le => rw [h ⟨i,le⟩ (Nat.lt_succ_self _)]
      · rfl
  unfold state
  rw [eq]

theorem live {f : Table n} (real : Ordered.Real (circuits n s) f) (i : ℕ) (hi : i ≤ 2^n) :
    ∃ a, (state n s f i).1 = some a := by
  have v := inv n s f i hi
  cases e : (state n s f i).1 with
  | none => rw [e] at v; exact False.elim (v real)
  | some a => exact ⟨a,rfl⟩

theorem force {H : ℕ} (full : Network.Full (circuits n s) H) (i : ℕ) (hi : i ≤ H) :
    ∃ f, Ordered.Real (circuits n s) f ∧ i * codeLen n s ≤ (state n s f i).2 := by
  induction i with
  | zero =>
    obtain ⟨f,r,_⟩ := Ordered.extend full (fun _ => false)
    exact ⟨f,r,by simp⟩
  | succ i ih =>
    obtain ⟨f,r,c⟩ := ih (by omega)
    have le := hi.trans full.1.le
    let x : Addr n := ⟨i,le⟩
    obtain ⟨a,ha⟩ := live r i (by omega)
    let D := circuits n s
    obtain ⟨g,rg,e⟩ := Ordered.extend full (Function.update f x (!D.eval a.code x))
    have old : Ordered.Agrees i g f := by
      intro y hy
      have ne : y ≠ x := by intro h; subst y; exact Nat.lt_irrefl _ hy
      exact (e y (by omega)).trans (Function.update_of_ne ne _ _)
    have miss : g x = !D.eval a.code x := by simpa using e x hi
    have active : ¬Quiet D a x (g x) := by simp [Quiet,miss]
    obtain ⟨b,hb⟩ := live rg (i+1) le
    let p := probe D (observe a x (g x))
    have step : state n s g (i+1) =
        ((play (bit n s) p).1,(state n s f i).2+(play (bit n s) p).2) := by
      rw [nextPrefix _ _ _ _ le,causal g f i old,ha]
      change ((play _ (Horizon.update D x (g x) (some a))).1,(state n s f i).2 +
        (play (bit n s) (Horizon.update D x (g x) (some a))).2) = _
      simp only [Horizon.update,if_neg active,p]
    have pay : codeLen n s ≤ (play (bit n s) p).2 := by
      apply probePrice
      rw [step] at hb
      exact hb ▸ (by simp : (some b) ≠ none)
    exact ⟨g,rg,by rw [step,Nat.succ_mul]; exact Nat.add_le_add c pay⟩

theorem monotone (f : Table n) (i j : ℕ) (le : i ≤ j) (hi : j ≤ 2^n) :
    (state n s f i).2 ≤ (state n s f j).2 := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [nextPrefix _ _ _ _ hi]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Lower bound for this algorithm, specific to its full extraction step. -/
theorem streamLower (h : Network.Regime n s) :
    ∃ f q w, Ordered.Real (circuits n s) f ∧
      execute n s language (List.ofFn f) = some (some w,q) ∧
      Solves (circuits n s) f w ∧ (codeLen n s)^2 ≤ 256*q ∧ q ≤ 14*(codeLen n s)^2 := by
  obtain ⟨H,full,b⟩ := Network.fullPrefix h
  obtain ⟨f,r,c⟩ := force full H le_rfl
  obtain ⟨a,ha⟩ := live r _ (le_refl (2^n))
  obtain ⟨out,ok,upper,_,u,_⟩ := streaming n s f
  rw [ha] at out ok
  refine ⟨f,_,a.code,r,out,ok,?_,upper.trans u⟩
  have m := c.trans (monotone f H (2^n) full.1.le le_rfl)
  nlinarith only [Nat.mul_le_mul_right (codeLen n s) b,m]
end Sparse.Short
