import Proof136.OnePass

/- The compact language receives data fields, without a serialized program.
   Unused historical hypotheses and the order of the free positions are
   semantically irrelevant. The truth function expands a fixed template. -/
namespace Sparse.Short
open Horizon
variable {n L s : ℕ}

def scale (n L : ℕ) := (L+1)*lg n L

theorem widths (n L : ℕ) :
    n + pWidth n L + yWidth n L ≤ 400*scale n L*(n+133*scale n L) := by
  have one : L+1 ≤ scale n L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have span : spanBits n L ≤ 132*scale n L := by
    have a : reps n L ≤ 132*lg n L := by unfold reps lg; omega
    unfold spanBits scale
    nlinarith only [Nat.mul_le_mul_left L a, Nat.zero_le (lg n L)]
  have bound : trials n L ≤ n+133*scale n L := by unfold trials; omega
  have m := Nat.mul_le_mul span bound
  have w := Nat.mul_le_mul_left (scale n L) bound
  unfold pWidth yWidth seedBits
  nlinarith [show 1 ≤ scale n L by omega, Nat.mul_le_mul_right n
    (show 1 ≤ scale n L by omega), Nat.mul_le_mul_right (scale n L)
    (show 1 ≤ scale n L by omega)]

theorem nearQuadratic (h : n ≤ L) :
    n+pWidth n L+yWidth n L ≤ 53600*((L+1)*lg n L)^2 := by
  have a : n ≤ scale n L := h.trans ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  apply (widths n L).trans
  apply le_trans (Nat.mul_le_mul_left (400*scale n L)
    (show n+133*scale n L ≤ 134*scale n L by omega))
  unfold scale
  exact le_of_eq (by ring)

def checkLen (n L : ℕ) := histWidth (n+1) (2*L+1)+((L+1)+((n+1)+(L+1)))
def block (n L : ℕ) :=
  (Sparse.history (entry n) (2*L+1)).pair
    ((natC (L+1)).pair ((natC (n+1)).pair ((Sparse.wire L).pair one)))

def summary (n L : ℕ) : Codec (Checkpoint n L) (checkLen n L) :=
  ⟨fun p => (block n L).put (p.log.map discard,p.u,p.i,p.old,p.last),
   fun w => let z := (block n L).get w
            ⟨z.1.map expand,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩⟩

def clean (p : Checkpoint n L) := {p with log := (p.log.map discard).map expand}
theorem recovered (p : Checkpoint n L) (h : Bounded p) :
    (summary n L).get ((summary n L).put p) = clean p := by
  have ok (e : Addr n × Bool) : (entry n).get ((entry n).put e) = e := by
    simp only [entry,pairGet,addressGet]; rfl
  have len : (p.log.map discard).length ≤ 2*L+1 := by simpa using h.1
  simp only [summary,block,pairGet,historyGet _ ok _ _ len,natRecover _ _ h.2.1,natRecover _ _ h.2.2]
  rfl

def rawLen (n L : ℕ) := checkLen n L + ((n+2) + (1+(L+L)))
def layout (n L : ℕ) := (summary n L).pair
  ((natC (n+2)).pair (one.pair ((Sparse.wire L).pair (Sparse.wire L))))

def fields (n L : ℕ) : Codec (Task n L) (rawLen n L) :=
  ⟨fun q => match q with
    | .pick p t r v => (layout n L).put (p,t,true,fun i => decide (i ∈ r),v)
    | .point p t => (layout n L).put (p,t,false,fun _ => false,fun _ => false),
   fun w => let z := (layout n L).get w
            if z.2.2.1 then .pick z.1 z.2.1 ((List.finRange L).filter z.2.2.2.1) z.2.2.2.2
            else .point z.1 z.2.1⟩

def norm : Task n L → Task n L
  | .pick p t r v => .pick (clean p) t ((List.finRange L).filter fun i => decide (i ∈ r)) v
  | .point p t => .point (clean p) t

theorem roundTrip (q : Task n L) (h : Shape q) :
    (fields n L).get ((fields n L).put q) = norm q := by
  cases q with
  | pick p t r v =>
    have ht := number_bits (a:=n+2) t (safeLiteral h.2.1)
    simp only [fields,layout,pairGet,recovered p h.1]
    simp only [natC,ht,one,Sparse.wire,id_eq,if_true,norm]
  | point p t =>
    have ht := number_bits (a:=n+2) t (safeLiteral (h.2.trans (Nat.le_succ _)))
    simp only [fields,layout,pairGet,recovered p h.1]
    simp only [natC,ht,one,Sparse.wire,id_eq,Bool.false_eq_true,if_false,norm]

theorem shaped (q : Task n L) (h : Shape q) : Shape (norm q) := by
  have cb (p : Checkpoint n L) (hp : Bounded p) : Bounded (clean p) :=
    ⟨by simpa [clean] using hp.1,hp.2⟩
  cases q with
  | pick p t r v => exact ⟨cb p h.1,h.2.1,(List.length_filter_le _ _).trans_eq List.length_finRange⟩
  | point p t => exact ⟨cb p h.1,h.2⟩

theorem normReply (D : Instance n L) (q : Task n L) : judge D (norm q) = judge D q := by
  have same (p : Checkpoint n L) : fits D (clean p).log = fits D p.log := by
    funext c
    simp [clean,fits,List.all_map,Function.comp_def,Horizon.discard,expand]
  have eq (p : Checkpoint n L) (c : Word L) (t : ℕ) : Horizon.dissent D (clean p).log c t = Horizon.dissent D p.log c t := by
    funext x
    simp only [Horizon.dissent,space,same]
  apply Bool.eq_iff_iff.mpr
  rw [judgeYes,judgeYes]
  cases q with
  | pick p t r v =>
    simp only [norm,Horizon.Yes,Horizon.Ready,Extends,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,eq,same]
    rfl
  | point p t =>
    simp only [norm,Horizon.Yes,Light,support,space,same]
    rfl

def size (n s : ℕ) := n+1+(s+1+rawLen n (codeLen n s))
def emit (q : Task n (codeLen n s)) :=
  Tableau.unary n ++ (Tableau.unary s ++ List.ofFn ((fields n _).put q))

theorem sizeEq (n s : ℕ) :
    size n s = (2*codeLen n s+1)*(n+2)+4*codeLen n s+3*n+s+8 := by
  rw [size,rawLen,checkLen,histWidth_eq]
  ring

theorem sent (q : Task n (codeLen n s)) : (emit q).length = size n s := by
  simp only [emit,size,Tableau.unary,List.length_append,List.length_replicate,List.length_singleton,List.length_ofFn]

end Sparse.Short
