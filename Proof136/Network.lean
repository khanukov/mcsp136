import Proof136.Bridge135
/- A semantic list of available wires, compiled through the MCSP-135 parser. -/
namespace Sparse.Network
open Format135
variable {n s k : ℕ}
abbrev Pool (n : ℕ) := List (Table n)
def input (i : Fin n) : Table n := fun x => x.val.testBit i.val
def base (n : ℕ) : Pool n := [fun _ => false, fun _ => true] ++ List.ofFn input
def gate (op : ℕ) (f g : Table n) : Table n := fun x =>
  if op = 0 then f x && g x else if op = 1 then f x || g x else !f x

inductive Made : Pool n → ℕ → Prop where
  | start : Made (base n) 0
  | add {b : Pool n} {k : ℕ} {f g : Table n} {op : ℕ}
      (prev : Made b k) (mem : f ∈ b) (mem' : g ∈ b) (ok : op < 3) :
      Made (b ++ [gate op f g]) (k+1)

variable {b : Pool n}
theorem length (h : Made b k) : b.length = n+2+k := by
  induction h with
  | start => simp [base]
  | add _ _ _ _ ih => simp [ih,Nat.add_assoc]

theorem keep (h : Made b k) : ∀ u ∈ base n, u ∈ b := by
  induction h with
  | start => exact fun _ m => m
  | add _ _ _ _ ih => exact fun u m => List.mem_append_left _ (ih u m)

def values (b : Pool n) (x : Addr n) := b.map (fun f => f x)

theorem locate {f : Table n} (m : f ∈ b) :
    ∃ i < b.length, ∀ x, (values b x).getD i false = f x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨i,hi,fun x => by simp [values,List.getD,List.getElem?_eq_getElem hi]⟩

theorem program (h : Made b k) (bound : k ≤ s) :
    let w := Format135.width n s
    ∃ body : Bits, body.length = k*(2+2*w) ∧
      ∀ (x : Addr n) (out r : ℕ) (tail : Bits),
        Format135.slots w out (body ++ tail) (values (base n) x) (k+r) =
        Format135.slots w out tail (values b x) r := by
  induction h with
  | start => exact ⟨[],by simp,fun x out r tail => by simp⟩
  | @add b k f g op prev fm gm ok ih =>
    let w := Format135.width n s
    obtain ⟨body,len,run⟩ := ih (by omega)
    obtain ⟨a,ha,fa⟩ := locate fm
    obtain ⟨j,hj,gj⟩ := locate gm
    let v := if op = 2 then 0 else j
    have bLen := length prev
    have room : n+s+1 < 2^w := Nat.lt_log2_self
    have hv : v < b.length := by unfold v; split <;> omega
    refine ⟨body ++ line w op a v,?_,fun x out r tail => ?_⟩
    · simp only [line,List.length_append,field,List.length_reverse,natWidth,len,Nat.succ_mul]
      unfold w
      omega
    obtain ⟨o1,o2⟩ := fieldRead 2 op (by omega) (field w a ++ (field w v ++ tail))
    obtain ⟨a1,a2⟩ := fieldRead w a (by omega) (field w v ++ tail)
    obtain ⟨b1,b2⟩ := fieldRead w v (by omega) tail
    have good : GoodGate (values b x).length op a v := by
      simp only [GoodGate,values,List.length_map]
      exact ⟨ok,ha,hv,fun ht => by simp [v,ht]⟩
    have val : resultBit (values b x) op a v = gate op f g x := by
      rcases show op = 0 ∨ op = 1 ∨ op = 2 by omega with rfl|rfl|rfl <;>
        simp [-List.getD_eq_getElem?_getD,gate,resultBit,v,fa,gj]
    rw [List.append_assoc,Nat.succ_add,← Nat.add_succ,run]
    change Format135.slots w out (line w op a v ++ tail) _ (r+1) = _
    rw [line,List.append_assoc,List.append_assoc,Format135.slots,o1,o2,a1,
      show 2+2*w = 2+w+w by omega,← List.drop_drop,← List.drop_drop,o2,a2,b1,
      ← List.drop_drop,o2,a2,b2,goodValue _ _ _ _ good,val]
    simp [values,w]

set_option maxHeartbeats 600000 in
theorem compile {f : Table n} (h : Made b k) (bound : k ≤ s) (mem : f ∈ b) :
    ∃ c, Solves (circuits n s) f c := by
  let w := Format135.width n s
  obtain ⟨body,len,run⟩ := program h bound
  obtain ⟨out,ho,output⟩ := locate mem
  let pad := List.replicate ((s-k)*(2+2*w)) false
  let c := field w k ++ (field w out ++ (body ++ pad))
  have sizeOK : c.length = Format135.size n s := by
    simp only [c,pad,List.length_append,field,List.length_reverse,natWidth,
      len,List.length_replicate,Format135.size,w]
    rw [← Nat.add_mul,Nat.add_sub_of_le bound]; omega
  have lb := length h
  have room : n+s+1 < 2^w := Nat.lt_log2_self
  have h1 := fieldRead w k (by omega) (field w out ++ (body ++ pad))
  have h2 := fieldRead w out (by omega) (body ++ pad)
  have hz : zeros pad = true := by simp [zeros,pad,List.all_replicate]
  have e (x : Addr n) : Format135.parse n s c x.val = some (f x) := by
    have e0 : [false,true] ++ (List.range n).map x.val.testBit = values (base n) x := by
      simp only [values,base,List.map_append,List.map_cons,List.map_nil,List.map_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i _ _
      simp [input]
    have rd := run x out 0 pad
    rw [Nat.add_zero] at rd
    rw [Format135.parse]
    simp only [sizeOK,true_and]
    change (if Format135.number (c.take w) ≤ s then
      Format135.slots w (Format135.number ((c.drop w).take w)) (c.drop (2*w))
        ([false,true] ++ (List.range n).map x.val.testBit) (Format135.number (c.take w)) else none) = _
    unfold c
    rw [h1.1,if_pos bound,h1.2,h2.1,show 2*w = w+w by omega,← List.drop_drop,h1.2,h2.2,
      e0,rd,Format135.slots,if_pos hz,readAt _ _ (by simp [values,ho]),output]
  have ok : valid n s c = true := by
    have z : Format135.parse n s c 0 = some (f ⟨0,by positivity⟩) := e ⟨0,by positivity⟩
    simp [valid,z]
  obtain ⟨g,hg,ev⟩ := compileBack c ok
  refine ⟨pack n s g,?_⟩
  simp only [Solves,circuits,coverage _ hg]
  exact ⟨hg,fun x => Option.some.inj ((ev x).symm.trans (e x))⟩
end Sparse.Network
