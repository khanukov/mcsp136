import Proof136.Horizon

namespace Sparse.Horizon
open Finset
variable {n L : ℕ} (D : Instance n L) (f : Table n)

def Quiet (D : Instance n L) (a : Active n L) (x : Addr n) (b : Bool) :=
  x.val < a.stop ∧ D.eval a.code x = b

instance (a : Active n L) (x : Addr n) (b : Bool) : Decidable (Quiet D a x b) := by
  unfold Quiet; infer_instance

theorem missed {a : Active n L} (x : Addr n) (h : Live D f x.val a)
    (key : Eligible L x) (lt : x.val < a.stop) (err : D.eval a.code x ≠ f x) :
    ∃ w, Light D (observe a x (f x)) w := by
  refine ⟨x,Nat.lt_succ_self _,key,?_⟩
  have eq : support D (observe a x (f x)) x = dissent D a.log a.code a.stop x := by
    ext g
    simp only [support,known,observe,if_true,dissent,mem_filter,lt,key,true_and]
    cases e : D.eval a.code x <;> cases b : f x <;> simp_all
  rw [eq]
  exact restrictSmall _ _ h.small x

theorem crossed {a : Active n L} (x : Addr n) (h : Live D f x.val a)
    (ge : a.stop ≤ x.val) {c} (hc : Solves D f c) :
    ∃ w, Light D (observe a x (f x)) w := by
  let p := observe a x (f x)
  have hp : Past D f p := observed D f x h
  by_contra no
  apply h.barrier c hc (ge.trans_lt x.isLt)
  apply small_accept _ _ (Nat.succ_pos _)
  intro y
  by_cases lt : y.val < a.stop+1 ∧ Eligible L y
  · have early : y.val < p.i := by change _ < x.val+1; omega
    have big : ¬ 16*(support D p y).card ≤ 15*limit a.u := by
      intro le
      apply no
      exact ⟨y,early,lt.2,small_accept _ _ (Nat.succ_pos _) (fun _ => le)⟩
    have splitCard : (support D p y).card + (dissent D a.log c (a.stop+1) y).card =
        (space D a.log).card := by
      simp only [support,dissent,lt.1,lt.2,true_and,hp.read _ early,hc.2]
      exact filter_card_add_filter_neg_card_eq_card (s := space D a.log) (fun g => D.eval g y = f y)
    have upper := h.upper
    unfold limit shrink at *
    omega
  · have empty : dissent D a.log c (a.stop+1) y = ∅ := by
      ext g; simp [dissent]; tauto
    simp [empty]

theorem mustFind (sep : Separated D) {a : Active n L} (x : Addr n) (h : Live D f x.val a)
    (fire : ¬Quiet D a x (f x)) (sol : ∃ c, Solves D f c) :
    ∃ w, Light D (observe a x (f x)) w := by
  by_cases lt : x.val < a.stop
  · obtain ⟨c,hc⟩ := sol
    have err : D.eval a.code x ≠ f x := fun e => fire ⟨lt,e⟩
    have key := sep a.code c x (fun y hy => (h.exactPast y hy).trans (hc.2 y).symm)
      (fun e => err (e.trans (hc.2 x)))
    exact missed D f x h key lt err
  · exact crossed D f x h (le_of_not_gt lt) sol.choose_spec

theorem stays {a : Active n L} (x : Addr n) (h : Live D f x.val a)
    (quiet : Quiet D a x (f x)) : Live D f (x.val+1) a := by
  refine { h with exactPast := ?_ }
  intro y hy
  by_cases lt : y.val < x.val
  · exact h.exactPast _ lt
  · have e : y = x := Fin.ext (by omega)
    rw [e]
    exact quiet.2

theorem startYes {p : Checkpoint n L} (hp : Past D f p) {c} (hc : Solves D f c) :
    Ready D p 0 c := by
  refine ⟨Nat.zero_le _,hp.keep c hc, fun x hx => (hc.2 _).trans (hp.read x hx).symm,
    small_accept _ _ (Nat.succ_pos _) ?_⟩
  simp [dissent]

theorem activated {p : Checkpoint n L} {c t} (hp : Past D f p)
    (hc : Ready D p t c) (stop : ¬ ∃ w, Ready D p (t+1) w) :
    Live D f p.i ⟨p.log,p.u,c,t⟩ := by
  refine ⟨hp.upper,hp.bounded.2.1,hp.pot,hp.keep,hc.2.1,?_,hc.2.2.2,?_,hp.fresh,hc.1⟩
  · exact fun x hx => (hc.2.2.1 x hx).trans (hp.read _ hx)
  · intro w hw lt yes
    exact stop ⟨w,lt,hp.keep _ hw,fun x hx => (hw.2 x).trans (hp.read x hx).symm,yes⟩

variable {Q : Type}
def bisect (q : ℕ → Q) : ℕ → ℕ → ℕ → Plan Q ℕ
  | 0, a, _ => .done a
  | k+1, a, b =>
    let m := (a+b)/2
    .ask (q m) fun bit => if bit then bisect q k m b else bisect q k a m

theorem adjacent (O : Q → Bool) (ok : Q → Prop) (q : ℕ → Q) (hi : ℕ)
    (good : ∀ i ≤ hi, ok (q i)) (k a b : ℕ)
    (loYes : O (q a) = true) (hiNo : O (q b) = false)
    (lt : a < b) (le : b ≤ hi) (width : b ≤ a + 2^k) :
    ∃ t, O (q t) = true ∧ O (q (t+1)) = false ∧ t < hi ∧
         play O (bisect q k a b) = (t,k) ∧ Only O ok (bisect q k a b) := by
  induction k generalizing a b with
  | zero =>
    simp at width
    have e : b = a+1 := by omega
    exact ⟨a,loYes,e ▸ hiNo,by omega,rfl,trivial⟩
  | succ k ih =>
    rw [pow_succ] at width
    have okMid := good ((a+b)/2) (by omega)
    cases e : O (q ((a+b)/2)) with
    | true =>
      obtain ⟨t,l,r,u,d,v⟩ := ih _ _ e hiNo (by omega) le (by omega)
      exact ⟨t,l,r,u,by simp [bisect,play,e,d],by simp [bisect,Only,e,okMid,v]⟩
    | false =>
      have ne : (a+b)/2 ≠ a := by intro z; rw [z,loYes] at e; contradiction
      obtain ⟨t,l,r,u,d,v⟩ := ih _ _ loYes e (by omega) (by omega) (by omega)
      exact ⟨t,l,r,u,by simp [bisect,play,e,d],by simp [bisect,Only,e,okMid,v]⟩

theorem boundaryYes (p : Checkpoint n L) (i : ℕ) :
    judge D (boundary p i) = true ↔ ∃ c, Ready D p (grid n L i) c := pickYes _ _ _

theorem nextNo (p : Checkpoint n L) {i : ℕ} (lt : i < extent n L+1)
    (yes : judge D (boundary p i) = true) (no : judge D (boundary p (i+1)) = false) :
    ¬ ∃ c, Ready D p (grid n L i + 1) c := by
  rintro ⟨c,le,fit,old,small⟩
  have bound : i < extent n L := by
    by_contra! ge
    rw [show i = extent n L by omega,gridEnd] at le
    omega
  apply Bool.eq_false_iff.mp no
  apply (boundaryYes _ _ _).mpr
  refine ⟨c,gridCap _ _ _ bound,fit,old,?_⟩
  have mono := gridMono n L (show i ≤ i+1 from Nat.le_succ i)
  have ne : grid n L i ≠ grid n L (i+1) := by
    intro e
    have eq : boundary p (i+1) = boundary p i := by unfold boundary; rw [e]
    rw [eq,yes] at no
    contradiction
  have eq : dissent D p.log c (grid n L (i+1)) = dissent D p.log c (grid n L i+1) := by
    funext x
    ext g
    simp only [dissent,mem_filter]
    constructor
    · rintro ⟨a,b,key,d⟩
      refine ⟨a,?_,key,d⟩
      by_cases h : x.val < grid n L i
      · omega
      · have := adjacentCell x key (le_of_not_gt h) b
        omega
    · rintro ⟨a,b,key,d⟩
      exact ⟨a,by omega,key,d⟩
  rw [eq]
  exact small

def location (n L j : ℕ) : Addr n :=
  ⟨min (grid n L (extent n L-j-1)) (2^n-1),by have := Nat.two_pow_pos n; omega⟩

theorem pointLocated (p : Checkpoint n L) {j : ℕ} (lt : j < extent n L)
    (yes : judge D (point p j) = true) (no : judge D (point p (j+1)) = false) :
    Light D p (location n L j) := by
  rw [judgeYes,point,Yes] at yes
  obtain ⟨x,b,h⟩ := yes
  have le : grid n L (extent n L-j-1) ≤ x.val := by
    by_contra! bad
    apply Bool.eq_false_iff.mp no
    rw [judgeYes,point,Yes,← Nat.sub_sub]
    exact ⟨x,bad,h⟩
  have a := adjacentCell x h.2.1 le (by rw [show extent n L-j-1+1 = extent n L-j by omega]; exact b)
  have eq : location n L j = x := Fin.ext (by simp only [location,a]; have := x.isLt; omega)
  rw [eq]
  exact h

end Sparse.Horizon
