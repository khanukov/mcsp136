import Proof136.Network

namespace Sparse.Network
variable {n k a : ℕ} {b : Pool n}

theorem mux (made : Made b k) {u v w : Table n} (hu : u ∈ b) (hv : v ∈ b) (hw : w ∈ b) :
    ∃ c : Pool n, Made c (k+4) ∧ b ⊆ c ∧ (fun x => if u x then v x else w x) ∈ c := by
  let t := gate 2 u u
  let y := gate 0 u v
  let z := gate 0 t w
  have m1 : Made (b ++ [t]) (k+1) := .add made hu hu (by decide)
  have m2 : Made (b ++ [t] ++ [y]) (k+2) :=
    .add m1 (List.mem_append_left _ hu) (List.mem_append_left _ hv) (by decide)
  have m3 : Made (b ++ [t] ++ [y] ++ [z]) (k+3) :=
    .add m2 (by simp) (by simp [hw]) (by decide)
  have m4 : Made (b ++ [t] ++ [y] ++ [z] ++ [gate 1 y z]) (k+4) :=
    .add m3 (by simp) (by simp) (by decide)
  have e : (fun x => if u x then v x else w x) = gate 1 y z := by
    funext x
    cases h : u x <;> simp [gate,y,z,t,h]
  exact ⟨_,m4,fun f hf => by simp [hf],by rw [e]; simp⟩

def takeBits (idx : Fin a → Fin n) (x : Addr n) : Word a := fun i => input (idx i) x

theorem tree (made : Made b k) (idx : Fin a → Fin n)
    (leaf : Word a → Table n) (mem : ∀ z, leaf z ∈ b) :
    ∃ c j, Made c j ∧ j+4 ≤ k+4*2^a ∧ b ⊆ c ∧
      (fun x => leaf (takeBits idx x) x) ∈ c := by
  induction a generalizing b k with
  | zero =>
    have e (x : Addr n) : takeBits idx x = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨b,k,made,by simp,fun _ h => h,by simp only [e]; exact mem _⟩
  | succ a ih =>
    let rest := fun i : Fin a => idx i.succ
    obtain ⟨B,i,mi,ci,sub,yes⟩ := ih made rest (fun z => leaf (Fin.cons true z)) (fun _ => mem _)
    obtain ⟨C,j,mj,cj,more,no⟩ := ih mi rest (fun z => leaf (Fin.cons false z)) (fun _ => sub (mem _))
    have read : input (idx 0) ∈ C := keep mj _ (by simp [base])
    obtain ⟨D,md,inc,out⟩ := mux mj read (more yes) no
    refine ⟨D,j+4,md,by rw [pow_succ]; omega,fun _ h => inc (more (sub h)),?_⟩
    have e : (fun x => leaf (takeBits idx x) x) =
        (fun x => if input (idx 0) x then leaf (Fin.cons true (takeBits rest x)) x
          else leaf (Fin.cons false (takeBits rest x)) x) := by
      funext x
      have v : takeBits idx x = Fin.cons (input (idx 0) x) (takeBits rest x) :=
        (Fin.cons_self_tail (takeBits idx x)).symm
      rw [v]
      cases input (idx 0) x <;> rfl
    rw [e]
    exact out

abbrev Column (a : ℕ) := Word a → Bool

theorem bank (idx : Fin a → Fin n) (l : List (Column a)) :
    ∃ b j, Made b j ∧ j ≤ l.length*(4*2^a) ∧
      ∀ u ∈ l, (fun x => u (takeBits idx x)) ∈ b := by
  induction l with
  | nil => exact ⟨_,0,Made.start,Nat.zero_le _,by simp⟩
  | cons u l ih =>
    obtain ⟨B,i,mi,price,all⟩ := ih
    have hm (z : Word a) : (fun _ : Addr n => u z) ∈ B := by
      apply keep mi
      cases u z <;> simp [base]
    obtain ⟨C,j,mj,bound,more,g⟩ := tree mi idx (fun z _ => u z) hm
    refine ⟨C,j,mj,by rw [List.length_cons,Nat.succ_mul]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact g
    · exact more (all v h)

theorem columns {d s : ℕ} (lo : Fin a → Fin n) (hi : Fin d → Fin n)
    (f : Word d → Column a) (cost : 2^(2^a)*(5*2^a)+4*2^d ≤ s) :
    ∃ c, Solves (circuits n s) (fun x => f (takeBits hi x) (takeBits lo x)) c := by
  classical
  obtain ⟨B,i,mi,price,all⟩ := bank lo (Finset.univ : Finset (Column a)).toList
  simp only [Finset.length_toList,Finset.card_univ,Column,Word,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at price
  obtain ⟨C,j,mj,bound,_,g⟩ := tree mi hi (fun z x => f z (takeBits lo x))
    (fun z => all (f z) (by simp))
  have h := Nat.mul_le_mul_left (2^(2^a)) (show 4*2^a ≤ 5*2^a by omega)
  exact compile mj (by omega : j ≤ s) g
end Sparse.Network
