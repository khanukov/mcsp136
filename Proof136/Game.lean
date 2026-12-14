import Proof136.Synthesis

namespace Sparse
variable {n L : ℕ}
abbrev Challenge (n L : ℕ) :=
  Addr n × Word L × Block n L × (Fin (rounds n L) → Block n L)

def challenge (P : Addr n → Word L → Bool) (M : ℕ) (H : Seeds n L M)
    (y : Challenge n L) : Bool :=
  let x := y.1
  let a := y.2.2.1
  let z := y.2.2.2
  if M ≤ 1 then decide (M = 1) && !(P x y.2.1)
  else decide ((∀ i, P x (a i) = true) → ∃ j : Fin (rounds n L),
    (∀ i, P x (z j i) = true) →
      hashBit flat (H j) a = hashBit flat (H j) (z j) → a = z j)

theorem gameSmall (S : Addr n → Finset (Word L)) (P : Addr n → Word L → Bool)
    (spec : ∀ x c, P x c = true ↔ c ∈ S x) (M : ℕ) :
    (∃ H : Seeds n L M, ∀ y, challenge P M H y = true) ↔ Small S M := by
  let x0 : Addr n := ⟨0,by positivity⟩
  let c0 : Word L := fun _ => false
  let a0 : Block n L := fun _ => c0
  let z0 : Fin (rounds n L) → Block n L := fun _ => a0
  by_cases h : M ≤ 1
  · rw [Small,if_pos h]
    constructor
    · rintro ⟨H,e⟩
      have f (x c) : M = 1 ∧ P x c = false := by
        simpa [challenge,h] using e (x,c,a0,z0)
      exact ⟨(f x0 c0).1,fun x c hc => Bool.eq_false_iff.mp (f x c).2 ((spec x c).mpr hc)⟩
    · rintro ⟨r,v⟩
      refine ⟨fun _ _ => 0,fun y => ?_⟩
      have e := Bool.eq_false_iff.mpr (mt (spec y.1 y.2.1).mp (v _ _))
      simp [challenge,h,r,e]
  · rw [Small,if_neg h]
    constructor
    · rintro ⟨H,e⟩
      refine ⟨H,fun x a z => ?_⟩
      simpa only [challenge,if_neg h,decide_eq_true_eq,spec,clear] using e (x,c0,a,z)
    · rintro ⟨H,e⟩
      refine ⟨H,fun y => ?_⟩
      simpa only [challenge,if_neg h,decide_eq_true_eq,spec,clear] using e y.1 y.2.2.1 y.2.2.2

def level : Request n L → ℕ
  | .count _ m | .synth _ m _ _ => m
  | _ => 0

abbrev ProofBits (u : Request n L) :=
  Word L × (Idx n L → Bool) × Seeds n L (level u)

-- Agreement is tested over the *bit positions*, not over all candidate codes.
def agrees {I : Type} [Fintype I] [DecidableEq I] (r : List I) (v w : I → Bool) :=
  decide (∀ i, i ∉ r → w i = v i)

def against (D : Instance n L) (l : Log n L) (w : Idx n L → Bool)
    (x : Addr n) (c : Word L) :=
  fits D l c && !(D.eval c x == vote D.eval (unpack w) x)

def matrix (D : Instance n L) :
    (u : Request n L) → ProofBits u → Challenge n L → Bool
  | .live l, p, _ => fits D l p.1
  | .count l M, p, y => decide (M > 2^L) || challenge (fun _ => fits D l) M p.2.2 y
  | .synth l M r v, p, y =>
    agrees r v p.2.1 && decide (∀ j, fits D l (unpack p.2.1 j) = true) &&
      challenge (against D l p.2.1) M p.2.2 y
  | .finalCode s r v, p, y =>
    agrees r v p.1 && D.valid p.1 && (D.eval p.1 y.1 == readLog D.eval y.1 s.log s.current)

def Wins (D : Instance n L) (u : Request n L) :=
  ∃ p : ProofBits u, ∀ y : Challenge n L, matrix D u p y = true

theorem gameSpec (D : Instance n L) (u : Request n L) : Wins D u ↔ Yes D u := by
  let c : Word L := fun _ => false
  let w : Idx n L → Bool := fun _ => false
  let y0 (x : Addr n) : Challenge n L := (x,c,fun _ => c,fun _ _ => c)
  let y := y0 ⟨0,by positivity⟩
  unfold Wins
  cases u with
  | live l =>
    rw [Yes]
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h y⟩,fun ⟨d,h⟩ => ⟨(d,w,fun _ _ => 0),fun _ => h⟩⟩
  | count l M =>
    rw [Yes,← gameSmall _ (fun _ => fits D l) (fun _ d => (membership _ _ _).symm)]
    by_cases b : M > 2^L
    · exact iff_of_true ⟨(c,w,fun _ _ => 0),fun z => by simp [matrix,b]⟩ (.inl b)
    · rw [or_iff_right b]
      constructor
      · rintro ⟨p,h⟩
        exact ⟨p.2.2,fun z => by simpa [matrix,b] using h z⟩
      · rintro ⟨H,h⟩
        exact ⟨(c,w,H),fun z => by simpa [matrix,b] using h z⟩
  | synth l M r v =>
    have test (a : Idx n L → Bool) := gameSmall (opp D.eval (space D l) (unpack a))
      (against D l a) (by intro x d; simp [against,opp]) M
    rw [Yes]
    constructor
    · rintro ⟨p,h⟩
      simp only [matrix,Bool.and_eq_true,agrees,decide_eq_true_eq] at h
      exact ⟨p.2.1,(h y).1.1,(h y).1.2,(test _).mp ⟨p.2.2,fun z => (h z).2⟩⟩
    · rintro ⟨a,ext,fit,small⟩
      obtain ⟨H,e⟩ := (test a).mpr small
      exact ⟨(c,a,H),fun z => by simp only [matrix,Bool.and_eq_true,agrees,decide_eq_true_eq]
                                 exact ⟨⟨ext,fit⟩,e z⟩⟩
  | finalCode s r v =>
    rw [Yes]
    constructor
    · rintro ⟨p,h⟩
      simp only [matrix,Bool.and_eq_true,agrees,decide_eq_true_eq,beq_iff_eq] at h
      exact ⟨p.1,(h y).1.1,(h y).1.2,fun x => (h (y0 x)).2⟩
    · rintro ⟨a,ext,ok,h⟩
      refine ⟨(a,w,fun _ _ => 0),fun z => ?_⟩
      simp only [matrix,Bool.and_eq_true,agrees,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨ext,ok⟩,h z.1⟩

theorem seedWidth (M : ℕ) (h : M ≤ 2^L+1) :
    bins n L M ≤ 2^((L+1)*copies n L+2) := by
  have w : 15*M/16 ≤ 2^(L+1) := by rw [pow_succ]; omega
  have e := Nat.pow_le_pow_left w (copies n L)
  rw [← pow_mul] at e
  unfold bins
  rw [pow_add _ _ 2]
  have := Nat.two_pow_pos ((L+1)*copies n L)
  omega
end Sparse
