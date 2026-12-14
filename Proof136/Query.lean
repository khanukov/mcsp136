import Mathlib.Logic.Equiv.Fin.Basic
import Proof136.Tableau
import Proof136.PolynomialTime

/- Number the tableau variables explicitly, pin the public input with unit
   clauses and leave the guess, challenge and trace as ordinary Boolean wires. -/
namespace Sparse.Tableau
open Pnp3.Complexity.Uniform.V1

variable {X Y : Type}
def rename (e : X → Y) (f : CNF X) : CNF Y :=
  f.map fun c => c.map fun p => (e p.1,p.2)

theorem renameSpec (e : X → Y) (a : Y → Bool) (f : CNF X) :
    sat a (rename e f) ↔ sat (a ∘ e) f := by
  simp [sat,holds,rename,Function.comp]
  constructor
  · intro h c hc
    obtain ⟨v,i,hi,rfl⟩ := h c hc
    exact ⟨i,hi⟩
  · intro h c hc
    obtain ⟨i,hi⟩ := h c hc
    exact ⟨_,i,hi,rfl⟩

theorem renameBound (e : X → Y) {f : CNF X} {l : Nat} (h : bounded f l) :
    bounded (rename e f) l := by
  refine ⟨by simp [rename,h.1],?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa using h.2 d hd

variable (M : UniformTM) (n B : Nat)

def traceBits := (B+1) * width M n B
def index : Slot M n B ≃ Fin (traceBits M n B) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let cell := (Equiv.prodCongr (Equiv.refl (Pos n B)) symbol).trans finProdFinEquiv
  let part := (Equiv.sumCongr (Equiv.refl (Pos n B)) cell).trans finSumFinEquiv
  let col := (Equiv.sumCongr (Equiv.refl (Fin M.stateCount)) part).trans finSumFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin (B+1))) col).trans finProdFinEquiv

def numberVar : Atom M n B → Fin (n + traceBits M n B)
  | .inl i => Fin.castAdd _ i
  | .inr r => Fin.natAdd n (index M n B r)

theorem numbered (x : Bitstring n) (z : Bitstring (traceBits M n B)) (b : Bool) :
    sat (Fin.append x z) (rename (numberVar M n B) (compile M n B b)) ↔
      sat (Sum.elim x (z ∘ index M n B)) (compile M n B b) := by
  rw [renameSpec]
  have h : Fin.append x z ∘ numberVar M n B = Sum.elim x (z ∘ index M n B) := by
    funext v
    cases v <;> simp [numberVar,Fin.append_left,Fin.append_right]
  rw [h]

variable {k : Nat} (a j : Nat) (w : Bitstring k)
def pins (t : Nat) : CNF (Fin (k+(a+j)+t)) :=
  block (fins k) fun i => [[(Fin.castAdd t (Fin.castAdd (a+j) i),w i)]]

theorem pinSpec (u : Bitstring k) (p : Bitstring a) (y : Bitstring j) {t : Nat}
    (z : Bitstring t) :
    sat (Fin.append (Fin.append u (Fin.append p y)) z) (pins a j w t) ↔ u = w := by
  rw [pins,blockSpec]
  simp [sat,holds,Fin.append_left,funext_iff]

def formula (b : Bool) :=
  pins a j w (traceBits M (k+(a+j)) B) ++
    rename (numberVar M (k+(a+j)) B) (compile M (k+(a+j)) B b)

theorem formulaBound (b : Bool) :
    bounded (formula M B a j w b) (k + clauses M (k+(a+j)) B) := by
  apply appendBound
  · rw [pins]
    simpa only [Nat.mul_one] using
      blockBound (fins k) (fun i => [[(Fin.castAdd (traceBits M (k+(a+j)) B)
        (Fin.castAdd (a+j) i),w i)]]) (n:=1) (by intro; simp [bounded])
  · exact renameBound _ (compileBound _ _ _ _)

theorem completion (b : Bool) (u : Bitstring k) (p : Bitstring a) (y : Bitstring j) :
    (∃ z, sat (Fin.append (Fin.append u (Fin.append p y)) z) (formula M B a j w b)) ↔
    u = w ∧ (AcceptsWithin M B (Fin.append u (Fin.append p y)) ↔ b = true) := by
  simp only [formula,satAppend,pinSpec,numbered,compileSpec]
  constructor
  · exact fun ⟨_,e,_,h⟩ => ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨actual M _ B (Fin.append u (Fin.append p y)) ∘ (index M _ B).symm,
      e,by funext s; simp,h⟩

/-- Satisfiability on the entire flat variable set, with no side condition. -/
def SAT {l : Nat} (f : CNF (Fin l)) := ∃ v, sat v f

theorem satSpec :
    SAT (formula M B a j w true) ↔
    ∃ p : Bitstring a, ∃ y : Bitstring j, AcceptsWithin M B (Fin.append w (Fin.append p y)) := by
  constructor
  · rintro ⟨v,h⟩
    let x := fun i => v (Fin.castAdd (traceBits M (k+(a+j)) B) i)
    let z := fun i => v (Fin.natAdd (k+(a+j)) i)
    let u := fun i => x (Fin.castAdd (a+j) i)
    let py := fun i => x (Fin.natAdd k i)
    let p := fun i => py (Fin.castAdd j i)
    let y := fun i => py (Fin.natAdd a i)
    have hp : Fin.append p y = py := Fin.append_castAdd_natAdd
    have hu : Fin.append u py = x := Fin.append_castAdd_natAdd
    have hx : Fin.append x z = v := Fin.append_castAdd_natAdd
    obtain ⟨e,hb⟩ := (completion M B a j w true u p y).mp ⟨z,by rwa [hp,hu,hx]⟩
    exact ⟨p,y,e ▸ hb.mpr rfl⟩
  · rintro ⟨p,y,h⟩
    obtain ⟨z,hz⟩ := (completion M B a j w true w p y).mpr ⟨rfl,iff_of_true h rfl⟩
    exact ⟨_,hz⟩

/-- Fixed two-block truth problem. The universally quantified assignment
    has three contiguous parts in the variable ordering, separated by p.
    Negating the width-five CNF gives a width-five DNF matrix. -/
def trueQBF (k a j t : Nat) (f : CNF (Fin (k+(a+j)+t))) :=
  ∃ p : Bitstring a, ∀ (u : Bitstring k) (y : Bitstring j) (z : Bitstring t),
    ¬ sat (Fin.append (Fin.append u (Fin.append p y)) z) f

theorem qbfSpec :
    trueQBF k a j (traceBits M (k+(a+j)) B) (formula M B a j w false) ↔
    ∃ p : Bitstring a, ∀ y : Bitstring j, AcceptsWithin M B (Fin.append w (Fin.append p y)) := by
  unfold trueQBF
  apply exists_congr
  intro p
  simp only [← not_exists,completion]
  simp

theorem decidesAccept {x : Bitstring n} {b : Bool} (h : DecidesWithin M B x b) :
    AcceptsWithin M B x ↔ b = true := by
  cases b
  · exact iff_of_false (fun ha => not_acceptsWithin_and_rejectsWithin M x ⟨ha,h⟩)
      (by decide)
  · exact iff_of_true h rfl

end Sparse.Tableau
