import Proof136.Encoding

/- The two Boolean reductions in Section 6. The second takes an actual
   machine deciding the guessed inner test within a specified budget. -/
namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1
variable (q : Question)

def inner (p : Bitstring q.guesses) :=
  q.bad ++ block (fins q.guesses) (fun i =>
    [[(Fin.castAdd q.aux (Fin.natAdd q.fixed (Fin.castAdd q.challenges i)), p i)]])

theorem innerBound (p : Bitstring q.guesses) {d : Nat} (h : bounded q.bad d) :
    bounded (inner q p) (d + q.guesses) := by
  apply appendBound h
  simpa only [Nat.mul_one] using blockBound (fins q.guesses) (fun i =>
    [[(Fin.castAdd q.aux (Fin.natAdd q.fixed (Fin.castAdd q.challenges i)), p i)]])
    (n:=1) (by intro; simp [bounded])

theorem innerSpec (p : Bitstring q.guesses) :
    SAT (inner q p) ↔ ∃ (u : Bitstring q.fixed) (y : Bitstring q.challenges) (z : Bitstring q.aux),
      sat (Fin.append (Fin.append u (Fin.append p y)) z) q.bad := by
  unfold SAT inner
  simp only [satAppend,blockSpec]
  constructor
  · rintro ⟨v,h,hp⟩
    let x := fun i => v (Fin.castAdd q.aux i)
    let z := fun i => v (Fin.natAdd (q.fixed+(q.guesses+q.challenges)) i)
    let u := fun i => x (Fin.castAdd (q.guesses+q.challenges) i)
    let py := fun i => x (Fin.natAdd q.fixed i)
    let y := fun i => py (Fin.natAdd q.guesses i)
    have e : (fun i => py (Fin.castAdd q.challenges i)) = p := by
      funext i
      simpa [sat,holds] using hp i
    have hp' : Fin.append p y = py := by rw [← e]; exact Fin.append_castAdd_natAdd
    have hu : Fin.append u py = x := Fin.append_castAdd_natAdd
    have hx : Fin.append x z = v := Fin.append_castAdd_natAdd
    exact ⟨u,y,z,by rwa [hp',hu,hx]⟩
  · rintro ⟨u,y,z,h⟩
    exact ⟨_,h,by simp [sat,holds,Fin.append_left,Fin.append_right]⟩

theorem innerReduction : truth q ↔ ∃ p, ¬ SAT (inner q p) := by
  simp [truth,trueQBF,innerSpec]

def publicWord : Bitstring (serialize q).length := (serialize q).get

def outer (M : UniformTM) (B : Nat) := formula M B q.guesses 0 (publicWord q) true

theorem outerBound (M : UniformTM) (B : Nat) :
    bounded (outer q M B)
      ((serialize q).length + clauses M ((serialize q).length+(q.guesses+0)) B) :=
  formulaBound _ _ _ _ _ _

theorem outerReduction (M : UniformTM) (B : Nat)
    (h : ∀ (p : Bitstring q.guesses) (empty : Bitstring 0),
      AcceptsWithin M B (Fin.append (publicWord q) (Fin.append p empty)) ↔
        ¬ SAT (inner q p)) :
    truth q ↔ SAT (outer q M B) := by
  rw [innerReduction,outer,satSpec]
  apply exists_congr
  intro p
  exact ⟨fun a => ⟨Fin.elim0,(h p _).mpr a⟩,fun ⟨z,a⟩ => (h p z).mp a⟩

end Sparse.Tableau
