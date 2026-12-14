import Proof136.Bounds

namespace Sparse
/- Decoders for the two quantifier blocks, with concrete bit layouts. -/
variable {A B : Type} {a b : ℕ}
def pairD (f : Word a → A) (g : Word b → B) (u : Word (a+b)) : A × B :=
  (f (fun i => u (Fin.castAdd b i)), g (fun j => u (Fin.natAdd a j)))

theorem pairOnto {f : Word a → A} {g : Word b → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (pairD f g) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := hf x
  obtain ⟨v,rfl⟩ := hg y
  exact ⟨Fin.append u v,by simp [pairD,Fin.append_left,Fin.append_right]⟩

def arrayD (m : ℕ) (f : Word a → A) (u : Word (a*m)) (j : Fin m) : A :=
  f (fun i => u (finProdFinEquiv (i,j)))

theorem arrayOnto {f : Word a → A} (m : ℕ) (hf : Function.Surjective f) :
    Function.Surjective (arrayD m f) := by
  intro v
  choose bits h using fun j => hf (v j)
  refine ⟨fun t => bits (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1,?_⟩
  funext j
  simp [arrayD,h]

def prodD (i j : ℕ) (f : Word a → A) (u : Word (a*(i*j))) (p : Fin i × Fin j) :=
  arrayD (i*j) f u (finProdFinEquiv p)

theorem prodOnto {f : Word a → A} (i j : ℕ) (hf : Function.Surjective f) :
    Function.Surjective (prodD i j f) := by
  intro v
  obtain ⟨u,e⟩ := arrayOnto (i*j) hf (fun t => v (finProdFinEquiv.symm t))
  exact ⟨u, by funext p; simp [prodD,e]⟩

def number (w : Word a) := (BitVec.ofBoolListLE (List.ofFn w)).toNat
theorem number_bits (v : ℕ) (h : v < 2^a) :
    number (fun i : Fin a => v.testBit i.val) = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold number
  rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE]
  by_cases hj : j < a
  · simp only [List.getD,List.getElem?_ofFn,dif_pos hj,Option.getD_some]
  · have bnd : v < 2^j := h.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))
    simp only [List.getD,List.getElem?_ofFn,dif_neg hj,Option.getD_none,Nat.testBit_lt_two_pow bnd]

def addrD (n : ℕ) (w : Word n) : Addr n := ⟨number w,by
  simpa using (BitVec.ofBoolListLE (List.ofFn w)).isLt⟩

theorem addrOnto (n : ℕ) : Function.Surjective (addrD n) := by
  intro x
  exact ⟨fun i => x.val.testBit i.val,Fin.ext (number_bits _ x.isLt)⟩

def residue (k m : ℕ) (w : Word k) : ZMod m := number w
theorem residueOnto {k m : ℕ} [NeZero m] (h : m ≤ 2^k) :
    Function.Surjective (residue k m) := by
  intro x
  refine ⟨fun i => x.val.testBit i.val,?_⟩
  unfold residue
  rw [number_bits _ ((ZMod.val_lt x).trans_le h),ZMod.natCast_zmod_val]

def panelD (n L : ℕ) (w : Word (K n*L)) : Idx n L → Bool := fun i => w (finProdFinEquiv i)
theorem panelOnto (n L : ℕ) : Function.Surjective (panelD n L) := by
  intro p
  exact ⟨fun j => p (finProdFinEquiv.symm j),by funext i; simp [panelD]⟩

variable {n L : ℕ}
def firstD (u : Request n L) : Word (firstBits n L) → ProofBits u :=
  pairD id (pairD (panelD n L) (arrayD (rounds n L)
    (prodD (copies n L) L (residue ((L+1)*copies n L+2) (bins n L (level u))))))

def secondD (n L : ℕ) : Word (secondBits n L) → Challenge n L :=
  let f := arrayD (copies n L) (id : Word L → Word L)
  pairD (addrD n) (pairD id (pairD f (arrayD (rounds n L) f)))

theorem firstOnto (u : Request n L) (h : ValidSize u) :
    Function.Surjective (firstD u) := by
  have le : level u ≤ 2^L+1 := by cases u <;> simp [level,ValidSize] at * <;> omega
  exact pairOnto Function.surjective_id (pairOnto (panelOnto n L)
    (arrayOnto _ (prodOnto _ _ (residueOnto (seedWidth _ le)))))

theorem secondOnto (n L : ℕ) : Function.Surjective (secondD n L) := by
  have h := arrayOnto (copies n L) (Function.surjective_id (α := Word L))
  exact pairOnto (addrOnto n) (pairOnto Function.surjective_id (pairOnto h (arrayOnto _ h)))

def verifier (D : Instance n L) (u : Request n L) (p : Word (firstBits n L))
    (y : Word (secondBits n L)) := matrix D u (firstD u p) (secondD n L y)

theorem binarySpec (D : Instance n L) (u : Request n L) (h : ValidSize u) :
    reply D u = true ↔ ∃ p : Word (firstBits n L), ∀ y : Word (secondBits n L),
      verifier D u p y = true := by
  rw [reply_eq,yes,← gameSpec]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,rfl⟩ := firstOnto u h p
    exact ⟨w,fun y => hp (secondD n L y)⟩
  · rintro ⟨p,hp⟩
    refine ⟨firstD u p,fun y => ?_⟩
    obtain ⟨w,rfl⟩ := secondOnto n L y
    exact hp w
end Sparse
