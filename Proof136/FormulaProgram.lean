import Proof136.ShortOracle

namespace Sparse.Stack
open Tableau Pnp3.Complexity.Uniform.V1
variable {a j k t d m n : ℕ}

/- Reshuffle argument wires so one universal block provides u,y,z, in
   that order. The guess p remains independent of the whole block. -/
def joinTape (x : Tape d m) (y : Tape d n) : Tape d (m+n) := Fin.append x y

theorem bitsJoin (ρ : Word d) (x : Tape d m) (y : Tape d n) :
    bits ρ (joinTape x y) = Fin.append (bits ρ x) (bits ρ y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [bits,joinTape,Fin.append_left,Fin.append_right]

theorem cutLeft (ρ : Word d) (x : Tape d (m+n)) (p : Word m) (y : Word n)
    (h : bits ρ x = Fin.append p y) : bits ρ (front x) = p := by
  funext i
  change bits ρ x (Fin.castAdd n i) = _
  rw [h,Fin.append_left]

theorem cutRight (ρ : Word d) (x : Tape d (m+n)) (p : Word m) (y : Word n)
    (h : bits ρ x = Fin.append p y) : bits ρ (back x) = y := by
  funext i
  change bits ρ x (Fin.natAdd m i) = _
  rw [h,Fin.append_right]

def shuffle (p : Tape d a) (r : Tape d (k+(j+t))) : Tape d (k+(a+j)+t) :=
  joinTape (joinTape (front r) (joinTape p (front (back r)))) (back (back r))

theorem shuffleSpec (p : Word a) (u : Word k) (y : Word j) (z : Word t) :
    bits (Fin.append p (Fin.append u (Fin.append y z)))
        (shuffle (first a (k+(j+t))) (second a (k+(j+t)))) =
      Fin.append (Fin.append u (Fin.append p y)) z := by
  have h := secondRead p (Fin.append u (Fin.append y z))
  have g := cutRight _ _ _ _ h
  rw [shuffle,bitsJoin,bitsJoin,bitsJoin,firstRead,cutLeft _ _ _ _ h,
    cutLeft _ _ _ _ g,cutRight _ _ _ _ g]

def clauseTerm (x : Tape d m) (c : Clause (Fin m)) :=
  anyOf c (fun l => same (ref (x l.1)) (.lit l.2))

def rejectCNF (x : Tape d m) (f : CNF (Fin m)) := flip (allOf f (clauseTerm x))

theorem rejectSpec (ρ : Word d) (x : Tape d m) (f : CNF (Fin m)) :
    (ev ρ (rejectCNF x f)).b = true ↔ ¬ sat (bits ρ x) f := by
  simp only [rejectCNF,flip,ev,uop,cellBit,Bool.not_eq_true',← Bool.not_eq_true,
    allSpec,clauseTerm,anySpec,same,bop,readRef,beq_iff_eq]
  rfl

def fromCNF (f : CNF (Fin (k+(a+j)+t))) :=
  issue a (k+(j+t)) (rejectCNF (shuffle (first a (k+(j+t))) (second a (k+(j+t)))) f)

theorem fromSpec (f : CNF (Fin (k+(a+j)+t))) :
    fixedLanguage (fromCNF f) = true ↔ trueQBF k a j t f := by
  rw [fromCNF,issueSpec]
  simp only [rejectSpec,trueQBF]
  apply exists_congr
  intro p
  constructor
  · intro h u y z
    have r := h (Fin.append u (Fin.append y z))
    rw [shuffleSpec] at r
    exact r
  · intro h r
    let u := fun i => r (Fin.castAdd (j+t) i)
    let yz := fun i => r (Fin.natAdd k i)
    let y := fun i => yz (Fin.castAdd t i)
    let z := fun i => yz (Fin.natAdd j i)
    have e : Fin.append u yz = r := Fin.append_castAdd_natAdd
    have g : Fin.append y z = yz := Fin.append_castAdd_natAdd
    rw [← e,← g,shuffleSpec]
    exact h u y z

theorem rejectCost (x : Tape d m) (f : CNF (Fin m)) (h : bounded f n) :
    size (rejectCNF x f) ≤ 2+n*22 := by
  have q (c : Clause (Fin m)) (hc : c ∈ f) : size (clauseTerm x c) ≤ 21 := by
    have b := foldCost .either (.lit false) c (fun l => same (ref (x l.1)) (.lit l.2))
      (N:=3) (by intro l; simp [same,size])
    change size (clauseTerm x c) ≤ 1+c.length*4 at b
    have := h.2 _ hc
    omega
  have w : size (allOf f (clauseTerm x)) ≤ 1+f.length*22 := by
    clear h
    induction f with
    | nil => simp [allOf,fold,size]
    | cons c l ih =>
      have r := ih (fun c hc => q c (List.mem_cons_of_mem _ hc))
      have a := q c List.mem_cons_self
      change size (E.binary .both (clauseTerm x c) (allOf l (clauseTerm x))) ≤ _
      rw [size,List.length_cons]
      omega
  rw [h.1] at w
  unfold rejectCNF flip
  rw [size]
  omega

theorem fromBound (f : CNF (Fin (k+(a+j)+t))) (h : bounded f n) :
    (fromCNF f).length ≤ wireCost (a+(k+(j+t))) (2+n*22) :=
  issueCost _ (rejectCost _ _ h)

/-- Each uniform polynomial-time matrix uses one fixed control and clock
    for every public word and pair of block lengths. The output bound
    counts bits, including the unary lexical representation. -/
theorem uniformToStack (L : Language) (h : UniformP L) :
    ∃ M : UniformTM, ∃ e : ℕ, ∀ k a j (w : Bitstring k),
      let m := k+(a+j)
      let B := polyClock e m
      let r := fromCNF (formula M B a j w false)
      (fixedLanguage r = true ↔
        ∃ p : Bitstring a, ∀ y : Bitstring j, L m (Fin.append w (Fin.append p y)) = true) ∧
      r.length ≤ wireCost (a+(k+(j+traceBits M m B))) (2+(k+clauses M m B)*22) := by
  obtain ⟨M,e,H⟩ := uniformReduction L h
  refine ⟨M,e,fun k a j w => ?_⟩
  dsimp only
  rw [fromSpec]
  have yes := H k a j w
  rw [answer,decide_eq_true_eq] at yes
  exact ⟨yes,fromBound _ (formulaBound M _ a j w false)⟩

end Sparse.Stack
