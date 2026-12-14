import Proof136.Polynomial

/- Discrete log exponents. There is no monotonicity condition on clocks.
   A bound is stated on every input, including length zero. -/
namespace Sparse.Rates

def bits (u : ℕ) := u.log2 + 1
def Clock (a b : ℕ) (T : ℕ → ℕ) :=
  ∃ c : ℕ, ∀ u, bits (T u)^b ≤ c * bits u^a

theorem compose {a b : ℕ} {T U : ℕ → ℕ} (hT : Clock a b T) (hU : Clock a b U) :
    Clock (a*a) (b*b) (fun u => U (T u)) := by
  obtain ⟨c,t⟩ := hT
  obtain ⟨d,v⟩ := hU
  refine ⟨d^b*c^a,fun u => ?_⟩
  change bits (U (T u))^(b*b) ≤ _
  calc
    _ = (bits (U (T u))^b)^b := pow_mul _ _ _
    _ ≤ (d*bits (T u)^a)^b := Nat.pow_le_pow_left (v _) _
    _ = d^b*(bits (T u)^b)^a := by rw [mul_pow,← pow_mul,Nat.mul_comm a b,pow_mul]
    _ ≤ d^b*(c*bits u^a)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (t u) a)
    _ = _ := by rw [mul_pow,mul_assoc,pow_mul]

def root (n : ℕ) := if n.sqrt * n.sqrt = n then n.sqrt else n.sqrt+1
def threshold (n : ℕ) := 2^root n

theorem rootSpec (n : ℕ) :
    n ≤ root n * root n ∧ (∀ i, n ≤ i*i → root n ≤ i) := by
  unfold root
  have a := Nat.sqrt_le n
  have b : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  constructor
  · split <;> omega
  · intro i hi
    by_cases e : i*i = n
    · have h : i ≤ n.sqrt := Nat.le_of_not_lt (fun he => by
        have := Nat.sqrt_lt.mp he
        omega)
      have h' : n.sqrt ≤ i := by nlinarith
      have : n.sqrt = i := by omega
      simp [this,e]
    · have := Nat.sqrt_lt.mpr (show n < i*i by omega)
      split <;> omega

theorem scale (n : ℕ) (hn : 1 ≤ n.sqrt) : n + threshold n + 2 ≤ 2^(4*n.sqrt) := by
  let p := n.sqrt
  have h : p+1 ≤ 2^p := Nat.lt_two_pow_self
  have nn : n ≤ 2^(2*p) := by
    rw [Nat.mul_comm 2 p,pow_mul,pow_two]
    exact (Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul h h)
  have ss : threshold n ≤ 2^(2*p) := by
    apply Nat.pow_le_pow_right (by decide)
    unfold root
    change 1 ≤ p at hn
    change (if p*p = n then p else p+1) ≤ _
    split <;> omega
  have g : 2 ≤ 2^(2*p) := by
    have : 1 ≤ 2*p := by omega
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) this
  calc
    _ ≤ 2^(2*p)*4 := by omega
    _ = 2^(2*p+2) := (pow_add 2 (2*p) 2).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold p; omega)

theorem shortBits (n e u : ℕ) (hn : 1 ≤ n.sqrt)
    (hu : u ≤ (n+threshold n+2)^e) :
    bits u ≤ (4*e+1)*n.sqrt := by
  have a := hu.trans (Nat.pow_le_pow_left (scale n hn) e)
  rw [← pow_mul,show 4*n.sqrt*e = 4*e*n.sqrt by ring] at a
  have h : u.log2 ≤ 4*e*n.sqrt := by
    by_cases z : u = 0
    · subst u; simp
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le z).trans a)
  rw [bits,Nat.succ_mul]
  omega

theorem smallPower {a b : ℕ} (hb : 0 < b) (gap : a < 2*b) (p n c x : ℕ)
    (hp : p*p ≤ n) (pos : 1 ≤ p) (hc : c ≤ p) (hx : x^b ≤ c*p^a) :
    x ≤ n := by
  apply (Nat.pow_le_pow_iff_left hb.ne').mp
  calc
    _ ≤ c*p^a := hx
    _ ≤ p*p^a := Nat.mul_le_mul_right _ hc
    _ = p^(a+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ p^(2*b) := Nat.pow_le_pow_right pos gap
    _ = (p*p)^b := by rw [pow_mul,pow_two]
    _ ≤ _ := Nat.pow_le_pow_left hp b

theorem eventuallySmall {a b : ℕ} {T : ℕ → ℕ} (hb : 0 < b)
    (gap : a < 2*b) (h : Clock a b T) (e z : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ (n+threshold n+2)^e, z*bits (T u) ≤ n := by
  obtain ⟨c,hc⟩ := h
  let M := z^b*c*(4*e+1)^a
  refine ⟨(M+1)*(M+1),?_⟩
  intro n hn u hu
  have p : M+1 ≤ n.sqrt := Nat.le_of_not_lt fun h => Nat.not_lt_of_ge hn (Nat.sqrt_lt.mp h)
  exact smallPower hb gap n.sqrt n M _ (Nat.sqrt_le n) (by omega) (by omega) (by
    rw [mul_pow]
    have t := (hc u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (shortBits n e u (by omega) hu) a))
    rw [mul_pow] at t
    simpa only [M,mul_assoc] using Nat.mul_le_mul_left (z^b) t)

def bill {n s : ℕ} {A : Type} (T : ℕ → ℕ) :
    Plan (Request n (codeLen n s)) A → ℕ
  | .done _ => 0
  | .ask u f => T (Stack.writeRequest u).length + bill T (f (Stack.calls n s u))

theorem billBound {n s : ℕ} {A : Type} (T : ℕ → ℕ)
    (p : Plan (Request n (codeLen n s)) A)
    (safe : Only (Stack.calls n s)
      (fun u => ValidSize u ∧ (Stack.writeRequest u).length ≤ Stack.maxBits n s) p)
    (v : ℕ) (h : ∀ u ≤ Stack.maxBits n s, T u ≤ v) :
    bill T p ≤ (play (Stack.calls n s) p).2 * v := by
  induction p with
  | done => exact Nat.zero_le _
  | ask u f ih =>
    rw [Only] at safe
    simp only [bill,play,Nat.succ_mul]
    exact (Nat.add_le_add (h _ safe.1.2) (ih _ safe.2)).trans_eq (Nat.add_comm _ _)

theorem cap {n u z : ℕ} (hz : 0 < z) (h : z*bits u ≤ n) :
    u ≤ 2^(n/z) := by
  have e := (Nat.le_div_iff_mul_le hz).mpr ((Nat.mul_comm (bits u) z).le.trans h)
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) e)

/-- Polynomial overhead in a query solver can be absorbed by choosing z.
    The bound applies to each length separately. -/
theorem planTime {a b : ℕ} {T : ℕ → ℕ} (hb : 0 < b)
    (gap : a < 2*b) (h : Clock a b T) (e z : ℕ) (hz : 0 < z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {A : Type} (p : Plan (Request n (codeLen n (threshold n))) A),
      Only (Stack.calls n (threshold n)) (fun u => ValidSize u ∧
        (Stack.writeRequest u).length ≤ Stack.maxBits n (threshold n)) p →
      (play (Stack.calls n (threshold n)) p).2 ≤ (n+threshold n+2)^e →
      Stack.maxBits n (threshold n) ≤ (n+threshold n+2)^e →
      (bill T p)^z ≤ 2^n := by
  have hid : Clock 1 1 id := ⟨1,fun _ => by simp⟩
  obtain ⟨N,hN⟩ := eventuallySmall hb gap h e (2*z)
  obtain ⟨K,hK⟩ := eventuallySmall (by decide) (by decide) hid e (2*z)
  refine ⟨max N K,?_⟩
  intro n hn A p safe hc hu
  have pos : 0 < 2*z := by omega
  have l := cap pos (hK n (by omega) _ hc)
  have r := billBound T p safe (2^(n/(2*z))) (fun u hv =>
    cap pos (hN n (by omega) u (hv.trans hu)))
  calc
    _ ≤ (2^(n/(2*z)) * 2^(n/(2*z)))^z :=
      Nat.pow_le_pow_left (r.trans (Nat.mul_le_mul_right _ l)) z
    _ = 2^((n/(2*z))*(2*z)) := by rw [← pow_add,← pow_mul]; congr 1; ring
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

/-- A bound of N times a fixed polynomial plus N fits the target envelope
    with an integer overhead exponent r satisfying r³ ≤ n². -/
theorem ordinary (e : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r : ℕ, r^3 ≤ n^2 ∧
      2^n*(n+threshold n+2)^e + 2^n ≤ 2^n*2^r := by
  let c := 4*e+1
  refine ⟨c^3*c^3,?_⟩
  intro n hn
  have h : c^3 ≤ n.sqrt := Nat.le_of_not_lt fun hh => Nat.not_lt_of_ge hn (Nat.sqrt_lt.mp hh)
  have hp : 1 ≤ n.sqrt := le_trans (Nat.pow_pos (show 0 < c by unfold c; omega)) h
  refine ⟨c*n.sqrt,?_,?_⟩
  · rw [mul_pow]
    calc
      _ ≤ n.sqrt*n.sqrt^3 := Nat.mul_le_mul_right _ h
      _ = (n.sqrt*n.sqrt)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.sqrt_le n) _
  · rw [← Nat.mul_succ]
    apply Nat.mul_le_mul_left
    have v := Nat.pow_le_pow_left (scale n hp) e
    rw [← pow_mul] at v
    have t : 4*n.sqrt*e+1 ≤ c*n.sqrt := by
      unfold c
      rw [Nat.succ_mul (4*e),show 4*n.sqrt*e=4*e*n.sqrt by ring]
      omega
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < 2 by decide) t)
    rw [pow_succ]
    have := Nat.two_pow_pos (4*n.sqrt*e)
    omega
end Sparse.Rates
