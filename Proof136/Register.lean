import Proof136.HorizonProgram

namespace Sparse.Horizon
open Stack
variable {n L : ℕ}

def entry (n : ℕ) := (address n).pair one

def discard (e : Event n L) := (e.x,e.label)
def expand (e : Addr n × Bool) : Event n L := ⟨e.1,e.2,fun _ _ => false⟩

theorem recover (l : Log n L) (h : Fresh l) :
    (l.map discard).map expand = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have old := h e (by simp)
    have eq : expand (discard e) = e := by
      cases e
      simp [expand,discard] at *
      exact old.symm
    simp only [List.map_cons,eq,ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

def payload (n L : ℕ) := 1+(histWidth (n+1) (2*L) + ((L+1)+(L+(n+1))))

def register (n L : ℕ) : Codec (Option (Active n L)) (payload n L) :=
  let u := one.pair ((Sparse.history (entry n) (2*L)).pair
    ((natC (L+1)).pair ((Sparse.wire L).pair (natC (n+1)))))
  ⟨fun m => match m with
    | none => fun _ => false
    | some a => u.put (true,a.log.map discard,a.u,a.code,a.stop),
   fun w => let z := u.get w
            if z.1 then some ⟨z.2.1.map expand,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩ else none⟩

theorem natRecover (m k : ℕ) (h : m ≤ 2^k) :
    (natC (k+1)).get ((natC (k+1)).put m) = m :=
  number_bits _ (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))

theorem storeExact (D : Instance n L) (f : Table n) {i m} (h : Inv D f i m) :
    (register n L).get ((register n L).put m) = m := by
  cases m with
  | none => rfl
  | some a =>
    change Live D f i a at h
    have ok (e : Addr n × Bool) : (entry n).get ((entry n).put e) = e := by
      simp only [entry,pairGet,addressGet]; rfl
    have le : (a.log.map discard).length ≤ 2*L := by
      rw [List.length_map]; exact depth _ _ h
    simp only [register,pairGet,historyGet _ ok _ _ le,recover _ h.fresh,
      natRecover _ _ h.cap,natRecover _ _ h.validStop]
    rfl

theorem persistentBits (n L : ℕ) :
    payload n L = 2*L*(n+2)+2*L+n+3 := by
  rw [payload,histWidth_eq]
  ring

theorem payloadPoly : Poly (fun n s => payload n (codeLen n s)) := by
  simp only [persistentBits]
  have t := timesPoly (constantPoly 2) codePoly
  exact plusPoly (plusPoly (plusPoly (timesPoly t (plusPoly nPoly (constantPoly 2))) t)
    nPoly) (constantPoly 3)

end Sparse.Horizon
