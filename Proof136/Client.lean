import Proof136.Boundary

namespace Sparse.Horizon
variable {n L : ℕ}

def initialCost (n L : ℕ) := L+depthBits n L+2
def changeCost (n L : ℕ) := depthBits n L+1+initialCost n L
def total (n L : ℕ) := initialCost n L + (2*L+1)*changeCost n L

def rank : Option (Active n L) → ℕ
  | none => 2*L+1
  | some a => a.log.length

def install (p : Checkpoint n L) : Plan (Task n L) (Option (Active n L)) :=
  .ask (pick p 0) fun yes =>
    if yes then (bisect (boundary p) (depthBits n L+1) 0 (extent n L+1)).thenDo fun i =>
      let t := grid n L i
      (extract (Task.pick p t)).thenDo fun c => .done (some ⟨p.log,p.u,c,t⟩)
    else .done none

def probe (D : Instance n L) (p : Checkpoint n L) : Plan (Task n L) (Option (Active n L)) :=
  .ask (point p 0) fun yes =>
    if yes then (bisect (point p) (depthBits n L) 0 (extent n L)).thenDo fun j =>
      install (record D p (location n L j))
    else .done none

def update (D : Instance n L) (x : Addr n) (b : Bool) :
    Option (Active n L) → Plan (Task n L) (Option (Active n L))
  | none => .done none
  | some a => if Quiet D a x b then .done (some a) else probe D (observe a x b)

variable (D : Instance n L) (f : Table n)
def scan : ℕ → Plan (Task n L) (Option (Active n L))
  | 0 => install (blank n L)
  | i+1 => if h : i < 2^n then (scan i).thenDo (update D ⟨i,h⟩ (f ⟨i,h⟩))
           else scan i

def answer (m : Option (Active n L)) := m.map Active.code

theorem installSpec (p : Checkpoint n L) (hp : Past D f p) :
    ∃ m k, play (judge D) (install p) = (m,k) ∧ Inv D f p.i m ∧
    k ≤ initialCost n L ∧ p.log.length ≤ rank m ∧ Only (judge D) Shape (install p) := by
  have ok (t) (ht : t ≤ 2^n+1) : Shape (pick p t) :=
    ⟨hp.bounded,ht,by simp⟩
  have ok0 := ok 0 (Nat.zero_le _)
  cases e : judge D (pick p 0) with
  | false =>
    refine ⟨none,1,by simp only [install,play,e,Bool.false_eq_true,if_false],?_,
      by unfold initialCost; omega,hp.bounded.1,by simp [install,Only,e,ok0]⟩
    rintro ⟨c,hc⟩
    have := (pickYes D p 0).mpr ⟨c,startYes D f hp hc⟩
    simp [e] at this
  | true =>
    have no : judge D (pick p (2^n+1)) = false := by
      rw [Bool.eq_false_iff,ne_eq,pickYes]
      rintro ⟨_,h⟩
      exact Nat.not_succ_le_self _ h.1
    have low : judge D (boundary p 0) = true := by simpa only [boundary,gridZero] using e
    have high : judge D (boundary p (extent n L+1)) = false := by
      simpa only [boundary,gridTop] using no
    obtain ⟨i,lo,hi,lt,eb,ob⟩ := adjacent (judge D) Shape (boundary p) (extent n L+1)
      (fun j _ => ok _ (gridBound _ _ j)) (depthBits n L+1) 0 (extent n L+1) low high
      (Nat.succ_pos _) le_rfl (by unfold extent; rw [pow_succ]; have := Nat.two_pow_pos (depthBits n L); omega)
    let t := grid n L i
    obtain ⟨c,hc,ec⟩ := extractSpec (judge D) (Task.pick p t) (Ready D p t)
      (fun _ _ => judgeYes _ _) ((boundaryYes D p i).mp lo)
    rw [Fintype.card_fin] at ec
    have live := activated D f hp hc (nextNo D p lt lo hi)
    have oc : Only (judge D) Shape (extract (Task.pick p t)) := by
      apply extractOnly
      intro r v le
      exact ⟨hp.bounded,gridBound n L i,by simpa using le⟩
    refine ⟨some ⟨p.log,p.u,c,t⟩,depthBits n L+1+(L+0)+1,?_,live,by unfold initialCost; omega,le_rfl,?_⟩
    · simp only [install,play,e,if_true]
      rw [chain _ _ _ eb (chain _ _ _ ec (j := 0) (b := some ⟨p.log,p.u,c,t⟩) rfl)]
    · simp only [install,Only,e,if_true]
      refine ⟨ok0,seqOnly _ _ ob ?_⟩
      rw [eb]
      exact seqOnly _ _ oc trivial

theorem probeSpec (sep : Separated D) {a : Active n L} (x : Addr n) (h : Live D f x.val a)
    (fire : ¬ Quiet D a x (f x)) :
    ∃ m k, play (judge D) (probe D (observe a x (f x))) = (m,k) ∧ Inv D f (x.val+1) m ∧
    k ≤ changeCost n L ∧ a.log.length+1 ≤ rank m ∧
    Only (judge D) Shape (probe D (observe a x (f x))) := by
  let p := observe a x (f x)
  have hp : Past D f p := observed D f x h
  have le : a.log.length ≤ 2*L := depth D f h
  have allowed (i) (_ : i ≤ extent n L) : Shape (point p i) :=
    ⟨hp.bounded,gridCap _ _ _ (Nat.sub_le _ _)⟩
  have ok := allowed 0 (Nat.zero_le _)
  change ∃ m k, play (judge D) (probe D p) = (m,k) ∧ _ ∧ _ ∧ _ ∧ Only _ _ (probe D p)
  cases e : judge D (point p 0) with
  | false =>
    refine ⟨none,1,by simp only [probe,play,e,Bool.false_eq_true,if_false],?_,
      by unfold changeCost; omega,Nat.succ_le_succ le,by simp [probe,Only,e,ok]⟩
    exact fun sol => Bool.eq_false_iff.mp e ((pointYes _ _).mpr (mustFind D f sep x h fire sol))
  | true =>
    have no : judge D (point p (extent n L)) = false := by
      rw [Bool.eq_false_iff,ne_eq,judgeYes,point,Yes,Nat.sub_self,gridZero]
      simp
    obtain ⟨j,lo,hi,lt,ew,ow⟩ := adjacent (judge D) Shape (point p) _ allowed (depthBits n L)
      0 (extent n L) e no (Nat.two_pow_pos _) le_rfl (by simp [extent])
    have hw := pointLocated D p lt lo hi
    obtain ⟨m,k,er,hm,kb,rb,o⟩ := installSpec D f _ (recorded D f hp le hw)
    refine ⟨m,depthBits n L+k+1,?_,hm,by unfold changeCost; omega,rb,?_⟩
    · simp only [probe,play,e,if_true]
      rw [chain _ _ _ ew er]
    · simp only [probe,Only,e,if_true]
      refine ⟨ok,seqOnly _ _ ow ?_⟩
      rw [ew]
      exact o

theorem updateSpec (sep : Separated D) (x : Addr n) (s : Option (Active n L)) (h : Inv D f x.val s) :
    ∃ m k, play (judge D) (update D x (f x) s) = (m,k) ∧ Inv D f (x.val+1) m ∧
    k ≤ changeCost n L ∧ rank s * changeCost n L + k ≤ rank m * changeCost n L ∧
    Only (judge D) Shape (update D x (f x) s) := by
  cases s with
  | none => exact ⟨none,0,rfl,h,Nat.zero_le _,le_rfl,trivial⟩
  | some a =>
    rw [update]
    split
    · rename_i ok
      exact ⟨some a,0,rfl,stays D f x h ok,Nat.zero_le _,le_rfl,trivial⟩
    · rename_i fire
      obtain ⟨m,k,e,i,b,r,o⟩ := probeSpec D f sep x h fire
      refine ⟨m,k,e,i,b,?_,o⟩
      have := Nat.mul_le_mul_right (changeCost n L) r
      rw [Nat.succ_mul] at this
      exact (Nat.add_le_add_left b _).trans this

theorem scanSpec (sep : Separated D) (i : ℕ) (hi : i ≤ 2^n) :
    ∃ m k, play (judge D) (scan D f i) = (m,k) ∧ Inv D f i m ∧
    k ≤ initialCost n L + rank m * changeCost n L ∧ Only (judge D) Shape (scan D f i) := by
  induction i with
  | zero =>
    obtain ⟨m,k,e,h,b,_,o⟩ := installSpec D f _ (initial D f)
    exact ⟨m,k,e,h,b.trans (Nat.le_add_right _ _),o⟩
  | succ i ih =>
    obtain ⟨s,k,e,h,b,o⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨m,j,u,g,_,r,v⟩ := updateSpec D f sep ⟨i,hi⟩ s h
    rw [scan,dif_pos (show i < 2^n from hi)]
    refine ⟨m,k+j,chain _ _ _ e u,g,by omega,seqOnly _ _ o ?_⟩
    rw [e]
    exact v

theorem totalBound {i : ℕ} {m : Option (Active n L)} (h : Inv D f i m) :
    initialCost n L + rank m * changeCost n L ≤ total n L := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  cases m with
  | none => exact le_rfl
  | some _ => exact (depth D f h).trans (Nat.le_succ _)

theorem exactResult {m : Option (Active n L)} (h : Inv D f (2^n) m) :
    Correct D f (answer m) := by
  cases m with
  | none => exact h
  | some a =>
    change Live D f _ a at h
    exact ⟨(Bool.and_eq_true _ _).mp h.member |>.1,fun x => h.exactPast x x.isLt⟩

theorem queryBound (n L : ℕ) : total n L ≤ 10*L^2+14*L+5 := by
  have d := depthBound n L
  unfold total changeCost initialCost
  nlinarith [Nat.mul_le_mul_left L d]

theorem quadratic (n L : ℕ) (hl : 4 ≤ L) : total n L ≤ 14*L^2 := by
  apply (queryBound n L).trans
  nlinarith

theorem shortDepth (hn : n ≤ L) : total n L ≤ 6*L^2+11*L+5 := by
  simp only [total,changeCost,initialCost,depthBits,if_pos hn]
  nlinarith [Nat.mul_le_mul_left L hn]

end Sparse.Horizon
