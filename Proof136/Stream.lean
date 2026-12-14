import Proof136.Synthesis

namespace Sparse
open Finset
variable {n L : ℕ}
abbrev Table (n : ℕ) := Addr n → Bool

def install (l : Log n L) : Plan (Request n L) (Option (Memory n L)) :=
  (rebuild l).thenDo fun p => .done (p.map (fun h => ⟨l,h⟩))

theorem installed (D : Instance n L) (l : Log n L) :
    ((space D l) = ∅ ∧ play (oracle D) (install l) = (none,1)) ∨
    ∃ p, Ready D l p ∧ play (oracle D) (install l) = (some ⟨l,p⟩,cost n L) := by
  rcases rebuildSpec D l with ⟨h,e⟩ | ⟨p,h,e⟩
  · exact .inl ⟨h,chain _ _ _ e (j := 0) rfl⟩
  · exact .inr ⟨p,h,chain _ _ _ e (j := 0) rfl⟩

def update (E : Eval n L) (x : Addr n) (b : Bool) :
    Option (Memory n L) → Plan (Request n L) (Option (Memory n L))
  | none => .done none
  | some s => if vote E s.current x = b then .done (some s)
              else install (⟨x,b,s.current⟩ :: s.log)

def finish : Option (Memory n L) → Plan (Request n L) (Option (Word L))
  | none => .done none
  | some s =>
    .ask (.finalCode s (List.finRange L) (fun _ => false)) fun b =>
      if b then (extract (.finalCode s)).thenDo (fun c => .done (some c))
      else .done none

variable (D : Instance n L) (f : Table n)
def Solves (c : Word L) := D.valid c = true ∧ ∀ x, D.eval c x = f x
def Correct : Option (Word L) → Prop
  | none => ¬ ∃ c, Solves D f c
  | some c => Solves D f c

def scan : ℕ → Plan (Request n L) (Option (Memory n L))
  | 0 => install []
  | k+1 =>
    if h : k < 2^n then
      (scan k).thenDo (update D.eval ⟨k,h⟩ (f ⟨k,h⟩))
    else .done none

structure Active (k : ℕ) (s : Memory n L) (t : ℕ) : Prop where
  ready : Ready D s.log s.current
  path : MCSP.Path (space D []).card s.log.length (space D s.log).card
  past : ∀ e ∈ s.log, e.x.val < k
  consistent : ∀ c, Solves D f c → c ∈ space D s.log
  replay : ∀ x : Addr n, x.val < k → readLog D.eval x s.log s.current = f x
  bill : t = (s.log.length+1)*cost n L

def Inv (k : ℕ) : Option (Memory n L) → ℕ → Prop
  | none, t => Correct D f none ∧ t ≤ (2*L+1)*cost n L+1
  | some s, t => Active D f k s t

theorem activeBound {k t : ℕ} {s : Memory n L} (a : Active D f k s t) :
    s.log.length ≤ 2*L := by
  apply MCSP.budget L a.path
  simpa [Fintype.card_fun] using card_le_univ (space D [])

theorem initial :
    ∃ s t, play (oracle D) (install []) = (s,t) ∧ Inv D f 0 s t := by
  have ok (c) (h : Solves D f c) : c ∈ space D [] := by simp [fits,h.1]
  rcases installed D [] with ⟨h,e⟩ | ⟨p,h,e⟩
  · refine ⟨_,_,e,?_,by omega⟩
    rintro ⟨c,hc⟩
    have := ok c hc
    simp [h] at this
  · exact ⟨_,_,e,h,.stop _ (card_pos.mpr h.1),by simp,ok,by simp,by simp⟩

theorem advanceInv (x : Addr n) {s : Option (Memory n L)} {t : ℕ}
    (a : Inv D f x.val s t) :
    ∃ s' j, play (oracle D) (update D.eval x (f x) s) = (s',j) ∧
      Inv D f (x.val+1) s' (t+j) := by
  cases s with
  | none => exact ⟨none,0,rfl,a⟩
  | some s =>
    change Active D f _ _ _ at a
    rw [update]
    split
    next agree =>
      refine ⟨some s,0,rfl,a.ready,a.path,fun e he => Nat.lt_succ_of_lt (a.past e he),
        a.consistent,?_,a.bill⟩
      intro y hy
      by_cases h : y.val < x.val
      · exact a.replay y h
      have e : y = x := Fin.ext (by omega)
      subst y
      cases el : s.log with
      | nil => exact agree
      | cons b l =>
        have lt : b.x < x := a.past b (by simp [el])
        simp [readLog,not_lt_of_ge lt.le,ne_of_gt lt,agree]
    next disagree =>
      let l : Log n L := ⟨x,f x,s.current⟩ :: s.log
      have keep (c) (hc : Solves D f c) : c ∈ space D l := by
        have h := (membership _ _ _).mp (a.consistent c hc)
        simp [fits] at h
        simp [l,fits,h.1,hc.2 x]; exact h.2
      rcases installed D l with ⟨empty,e⟩ | ⟨p,ready,e⟩
      · refine ⟨_,_,e,?_,?_⟩
        · rintro ⟨c,hc⟩
          have := keep c hc; simp [empty] at this
        · rw [a.bill]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ (activeBound D f a))) _
      · have eq : space D l = opp D.eval (space D s.log) s.current x := by
          ext c
          simp only [opp,mem_filter,membership,l,fits,List.all_cons,Bool.and_eq_true,beq_iff_eq]
          cases hb : f x <;> cases hv : vote D.eval s.current x <;>
            cases hd : D.eval c x <;> simp [hb,hv] at disagree ⊢
        have shrink : 25*(space D l).card < 16*(space D s.log).card := eq ▸ a.ready.2 x
        refine ⟨_,_,e,ready,MCSP.extendPath a.path (card_pos.mpr ready.1) shrink,?_,keep,?_,?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with he | he
          · subst b; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (a.past b he)
        · intro y hy
          by_cases h : y < x
          · simp [l,readLog,h,a.replay y h]
          · have eq' : y = x := Fin.ext (by change ¬ y.val < x.val at h; omega)
            simp [l,readLog,eq']
        · simp [l,a.bill,Nat.succ_mul]

theorem scanInv (k : ℕ) (hk : k ≤ 2^n) :
    ∃ s t, play (oracle D) (scan D f k) = (s,t) ∧ Inv D f k s t := by
  induction k with
  | zero => exact initial D f
  | succ k ih =>
    obtain ⟨s,t,run,a⟩ := ih (by omega)
    obtain ⟨s',j,h,b⟩ := advanceInv D f ⟨k,hk⟩ a
    rw [scan,dif_pos (show k < 2^n from hk)]
    exact ⟨s',t+j,chain _ _ _ run h,b⟩

def search := (scan D f (2^n)).thenDo finish

theorem finalSpec {s : Memory n L} {t : ℕ} (a : Active D f (2^n) s t) :
    ∃ o j, play (oracle D) (finish (some s)) = (o,j) ∧ Correct D f o ∧ j ≤ 1+L := by
  have check (c : Word L) : MatchCode D s c ↔ Solves D f c := by
    simp only [MatchCode, Solves, a.replay _ (Fin.isLt _)]
  have full : oracle D (.finalCode s (List.finRange L) (fun _ => false)) = true ↔
      ∃ c, Solves D f c := by
    rw [yes,Yes]
    simp [Extends,check]
  by_cases ok : ∃ c, Solves D f c
  · obtain ⟨w,hw,e⟩ := extractSpec (oracle D) (.finalCode s) (MatchCode D s)
      (fun _ _ => yes _ _) (by simpa only [check] using ok)
    refine ⟨some w,L+1,?_,(check _).mp hw,by omega⟩
    rw [finish,play,full.mpr ok,if_pos rfl]
    have got := chain _ _ (fun c => .done (some c)) e (j := 0) (b := some w) rfl
    simp [got]
  · refine ⟨none,1,?_,ok,by omega⟩
    rw [finish,play,Bool.eq_false_iff.mpr (mt full.mp ok)]
    rfl

theorem streamSearch :
    ∃ o t, play (oracle D) (search D f) = (o,t) ∧ Correct D f o ∧
      t ≤ (2*L+1)*(1+L+K n*L)+1+L := by
  obtain ⟨s,t,h,a⟩ := scanInv D f (2^n) le_rfl
  cases s with
  | none =>
    change Correct D f none ∧ t ≤ (2*L+1)*cost n L+1 at a
    exact ⟨none,t+0,chain _ _ finish h (j := 0) rfl,a.1,
      a.2.trans (Nat.le_add_right _ _)⟩
  | some s =>
    change Active D f _ _ _ at a
    obtain ⟨o,j,e,hc,b⟩ := finalSpec D f a
    refine ⟨o,t+j,chain _ _ finish h e,hc,?_⟩
    rw [a.bill, Nat.add_assoc _ 1 L]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (activeBound D f a))) b
end Sparse
