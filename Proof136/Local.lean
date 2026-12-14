import Proof136.Packet

namespace Sparse
variable {n L : ℕ}
def memoryBits (n L : ℕ) := 1 + (histWidth (n+(1+K n*L)) (2*L) + K n*L)

def memoryC (n L : ℕ) : Codec (Option (Memory n L)) (memoryBits n L) :=
  let u := one.pair ((history (eventC n L) (2*L)).pair (panelC n L))
  ⟨fun s => match s with
    | none => fun _ => false
    | some m => u.put (true,m.log,m.current),
   fun w => let p := u.get w; if p.1 then some ⟨p.2.1,p.2.2⟩ else none⟩

theorem restore (s : Option (Memory n L)) (h : ∀ m, s = some m → m.log.length ≤ 2*L) :
    (memoryC n L).get ((memoryC n L).put s) = s := by
  cases s with
  | none => rfl
  | some m =>
    simp only [memoryC,pairGet,historyGet _ (eventGet n L) _ _ (h m rfl),panelGet]
    rfl

variable (D : Instance n L)
theorem installCost (l : Log n L) (h : l.length ≤ 2*L+1) :
    (play (viaWire D) (install l)).2 ≤ cost n L := by
  have ok := installOnly D l h
  rw [← reply_eq] at ok
  rw [(transport D _ ok).1,reply_eq]
  rcases installed D l with ⟨_,e⟩ | ⟨p,_,e⟩
  · rw [e]; unfold cost; simp; omega
  · rw [e]

theorem updateCost (x : Addr n) (b : Bool) (s : Option (Memory n L))
    (h : ∀ m, s = some m → m.log.length ≤ 2*L) :
    (play (viaWire D) (update D.eval x b s)).2 ≤ cost n L := by
  cases s with
  | none => exact Nat.zero_le _
  | some m =>
    rw [update]
    split
    · exact Nat.zero_le _
    exact installCost D _ (Nat.succ_le_succ (h m rfl))

theorem outputCost (s : Option (Memory n L)) (h : ∀ m, s = some m → m.log.length ≤ 2*L) :
    (play (viaWire D) (finish s)).2 ≤ L+1 := by
  cases s with
  | none => exact Nat.zero_le _
  | some m =>
    have safe : Only (reply D) ValidSize (finish (some m)) := by
      simp only [finish,Only]
      refine ⟨⟨h m rfl,by simp⟩,?_⟩
      split
      · apply seqOnly _ _ _ (by trivial)
        exact extractOnly _ (fun _ _ hr => ⟨h m rfl,by simpa using hr⟩)
      · trivial
    rw [(transport D _ safe).1,reply_eq,finish,play]
    split
    next e =>
      rw [yes,Yes] at e
      obtain ⟨c,_,ok⟩ := e
      obtain ⟨w,_,got⟩ := extractSpec (oracle D) (.finalCode m) (MatchCode D m)
        (fun _ _ => yes _ _) ⟨c,ok⟩
      rw [chain _ _ _ got (j := 0) (b := some w) rfl]
      simp
    · simp [play]
end Sparse
