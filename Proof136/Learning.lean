import Proof136.Packet

/- Realizable equivalence learning. A teacher may choose any counterexample
   after seeing the current hypothesis and the whole interaction history. -/
namespace Sparse
open Finset
variable {n L : ℕ} (D : Instance n L) (f : Table n)

abbrev Teacher (n L : ℕ) := Log n L → Panel n L → Option (Addr n)

def Honest (T : Teacher n L) := ∀ l p, match T l p with
  | none => ∀ x, vote D.eval p x = f x
  | some x => vote D.eval p x ≠ f x

/-- Each counterexample needs no label bit. The true Boolean label is the
    opposite of the panel's prediction. Return the hypothesis and counts
    of equivalence questions and binary replies. -/
def learn (T : Teacher n L) : ℕ → Log n L → Option (Panel n L) × ℕ × ℕ
  | 0, _ => (none,0,0)
  | fuel+1,l =>
    let z := play (viaWire D) (install l)
    match z.1 with
    | none => (none,0,z.2)
    | some s =>
      match T l s.current with
      | none => (some s.current,1,z.2)
      | some x =>
        let r := learn T fuel (⟨x,!(vote D.eval s.current x),s.current⟩ :: l)
        (r.1,r.2.1+1,r.2.2+z.2)

theorem learnFrom (T : Teacher n L) (honest : Honest D f T) (fuel : ℕ) (l : Log n L)
    (room : 2*L < fuel+l.length)
    (path : MCSP.Path (space D []).card l.length (space D l).card)
    (c : Word L) (target : Solves D f c) (keep : c ∈ space D l) :
    ∃ p k, learn D T fuel l = (some p,k,k * cost n L) ∧
      k ≤ fuel ∧ ∀ x, vote D.eval p x = f x := by
  have bound : l.length ≤ 2*L := by
    apply MCSP.budget L path
    simpa [Fintype.card_fun] using card_le_univ (space D [])
  induction fuel generalizing l with
  | zero => omega
  | succ fuel ih =>
    have wire : play (viaWire D) (install l) = play (oracle D) (install l) := by
      rw [← reply_eq]
      exact (transport D _ (by rw [reply_eq]; exact installOnly D l (by omega))).1
    rcases installed D l with ⟨he,_⟩ | ⟨p,hp,hr⟩
    · simp [he] at keep
    rw [learn,wire,hr]
    have ok := honest l p
    cases ht : T l p with
    | none =>
      simp only [ht] at ok
      exact ⟨p,1,by simp [ht],by omega,ok⟩
    | some x =>
      simp only [ht] at ok
      let l' : Log n L := ⟨x,!(vote D.eval p x),p⟩ :: l
      have eq : space D l' = opp D.eval (space D l) p x := by
        ext w
        simp only [opp,mem_filter,membership,l',fits,List.all_cons,Bool.and_eq_true,beq_iff_eq]
        cases hv : vote D.eval p x <;> cases hd : D.eval w x <;> simp
      have survives : c ∈ space D l' := by
        rw [eq,opp,mem_filter]
        exact ⟨keep,by simpa [target.2 x] using Ne.symm ok⟩
      have shrink : 25*(space D l').card < 16*(space D l).card := eq ▸ hp.2 x
      have path' : MCSP.Path (space D []).card l'.length (space D l').card :=
        MCSP.extendPath path (card_pos.mpr ⟨c,survives⟩) shrink
      have bound' : l'.length ≤ 2*L := by
        apply MCSP.budget L path'
        simpa [Fintype.card_fun] using card_le_univ (space D [])
      obtain ⟨q,k,result,hk,good⟩ := ih l' (by simp [l']; omega) path' survives bound'
      refine ⟨q,k+1,?_,by omega,good⟩
      simp only [ht]
      change ((learn D T fuel l').1, (learn D T fuel l').2.1+1,
        (learn D T fuel l').2.2 + cost n L) = _
      simp [result,Nat.succ_mul]

theorem equivalenceLearning (T : Teacher n L) (honest : Honest D f T)
    (realizable : ∃ c, Solves D f c) :
    ∃ p k, learn D T (2*L+1) [] = (some p,k,k * cost n L) ∧
      k ≤ 2*L+1 ∧ ∀ x, vote D.eval p x = f x := by
  obtain ⟨c,hc⟩ := realizable
  have keep : c ∈ space D [] := by simp [fits,hc.1]
  exact learnFrom D f T honest _ _ (by simp) (.stop _ (card_pos.mpr ⟨_,keep⟩)) c hc keep

end Sparse
