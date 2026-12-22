import BidegreeAdjugate

/-!
# Coordinates on the hyperplane trace cut

Move the largest normal coordinate to index 3 by flipping factors.
The entries 00, 01, 02, 11, 22 then control the other eleven,
uniformly in the normal.
-/

namespace TwoMarked.Bidegree

open Finset Matrix

def flipMap (r : Fin 4) : Fin 4 → Fin 4 :=
  ![![3,2,1,0], ![2,3,0,1], ![1,0,3,2], ![0,1,2,3]] r

def flipPerm (r : Fin 4) : Perm4 :=
  ⟨flipMap r,flipMap r,(by revert r; exact show ∀ r, ∀ i, flipMap r (flipMap r i) = i by decide),
    (by revert r; exact show ∀ r, ∀ i, flipMap r (flipMap r i) = i by decide)⟩

lemma flip_end : ∀ r, flipPerm r 3 = r := by decide

def flipMat (r : Fin 4) (A : Mat) : Mat := A.submatrix (flipPerm r) (flipPerm r)

lemma flip_trace (z : Form) (r : Fin 4) :
    flipMat r (mat z) 0 3 = flipMat r (mat z) 1 2 := by
  fin_cases r <;> rfl

variable {A : Mat} {n : Normal} {r : Fin 4} {T R : ℕ}

lemma flip_kills (r : Fin 4) (hn : Kills n A) : Kills (n ∘ flipPerm r) (flipMat r A) := by
  intro j
  exact (Equiv.sum_comp (flipPerm r) (fun i => n i * A i (flipPerm r j))).trans (hn _)

def keepFive (A : Mat) : Fin 5 → ℤ := ![A 0 0,A 0 1,A 0 2,A 1 1,A 2 2]

lemma keep_bound (h : ∀ i j, |A i j| ≤ (R:ℤ)) (i : Fin 5) :
    |keepFive A i| ≤ (R:ℤ) := by
  fin_cases i
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 1 1
  · exact h 2 2

lemma fourth_bound (hn : large n 3) {v : Normal}
    (h : ∑ i, n i * v i = 0)
    (h₀ : |v 0| ≤ (T:ℤ)) (h₁ : |v 1| ≤ (T:ℤ)) (h₂ : |v 2| ≤ (T:ℤ)) :
    ∀ i, |v i| ≤ ((3*T:ℕ):ℤ) := by
  apply omitted_bound (by decide : 0 < 3) hn h
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

theorem recoverFive (hs : A.IsSymm) (ht : A 0 3 = A 1 2)
    (hn : large n 3) (hk : Kills n A) (h : ∀ i, |keepFive A i| ≤ (T:ℤ)) :
    ∀ i j, |A i j| ≤ ((27*T:ℕ):ℤ) := by
  have hh {U : ℕ} (i : Fin 4)
      (h₀ : |A i 0| ≤ (U:ℤ)) (h₁ : |A i 1| ≤ (U:ℤ)) (h₂ : |A i 2| ≤ (U:ℤ)) :
      ∀ j, |A i j| ≤ ((3*U:ℕ):ℤ) := by
    apply fourth_bound hn _ h₀ h₁ h₂
    exact (sum_congr rfl (fun j _ => by rw [hs.apply j i])).trans (hk i)
  have h₀ := hh 0 (h 0) (h 1) (h 2)
  have h₁₂ : |A 1 2| ≤ ((3*T:ℕ):ℤ) := ht ▸ h₀ 3
  have h₁ := hh 1 (by rw [hs.apply 0 1]; exact h₀ 1)
    (show |A 1 1| ≤ ((3*T:ℕ):ℤ) from (h 3).trans (by omega)) h₁₂
  have h₂ := hh 2 (by rw [hs.apply 0 2]; exact h₀ 2)
    (by rw [hs.apply 1 2]; exact h₁₂)
    (show |A 2 2| ≤ ((3*T:ℕ):ℤ) from (h 4).trans (by omega))
  intro i j
  have hv := fourth_bound hn (v:=fun k => A k j) (hk j) ((h₀ j).trans (by
    omega : ((3*T:ℕ):ℤ) ≤ ((3*(3*T):ℕ):ℤ))) (h₁ j) (h₂ j) i
  exact hv.trans (by omega)

def hyperCode (R T : ℕ) (r : Fin 4) (z : Form) : Fin 5 → ℕ :=
  fun i => (keepFive (flipMat r (mat z)) i + R).toNat / (T+1)

variable {p : ℕ} {x y : ℤ} {z v : Form}

lemma hyperCode_mem (hz : z ∈ shortDual p x y R) :
    hyperCode R T r z ∈ digitBox 5 R T := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_range.mpr (Nat.lt_succ_of_le (digit_le (keep_bound
    (A:=flipMat r (mat z)) (fun a b => mat_bound hz _ _) i)))

lemma kills_sub (h : Kills n (mat z)) (h' : Kills n (mat v)) : Kills n (mat (z-v)) := by
  intro j
  change ∑ i, n i * (mat z i j - mat v i j) = 0
  simp [mul_sub,sum_sub_distrib,h j,h' j]

lemma mat_radius (hz : z ∈ shortDual p x y R) (h : ∀ i j, |mat z i j| ≤ (T:ℤ)) :
    z ∈ shortDual p x y T := by
  have hm : ∀ t : Coord, ∃ i j, pairIdx (slots i) (slots j) = t := by decide
  apply mem_dual.mpr
  refine ⟨?_,(mem_dual.mp hz).2⟩
  intro t
  obtain ⟨i,j,rfl⟩ := hm t
  exact h i j

theorem hyperCode_close (hn : large n r)
    (hz : z ∈ shortDual p x y R) (hv : v ∈ shortDual p x y R)
    (h : Kills n (mat z)) (h' : Kills n (mat v))
    (he : hyperCode R T r z = hyperCode R T r v) :
    z-v ∈ shortDual p x y (27*T) := by
  have hk : large (n ∘ flipPerm r) 3 := by
    simp only [large,Function.comp_apply,flip_end]
    exact ⟨hn.1,fun j => hn.2 _⟩
  have ht (i : Fin 5) :
      |keepFive (flipMat r (mat (z-v))) i| ≤ (T:ℤ) := by
    have hh := digit_width (e:=T+1)
      (keep_bound (A:=flipMat r (mat z)) (fun a b => mat_bound hz _ _) i)
      (keep_bound (A:=flipMat r (mat v)) (fun a b => mat_bound hv _ _) i)
      (congrFun he i)
    have hd : keepFive (flipMat r (mat (z-v))) i =
        keepFive (flipMat r (mat z)) i - keepFive (flipMat r (mat v)) i := by
      fin_cases i <;> rfl
    rw [hd]
    omega
  have hd := recoverFive ((mat_symm (z-v)).submatrix (flipPerm r)) (flip_trace (z-v) r)
    hk (flip_kills r (kills_sub h h')) ht
  apply mat_radius (dual_sub hz hv)
  intro i j
  simpa [flipMat] using hd ((flipPerm r).symm i) ((flipPerm r).symm j)

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.hyperCode_close
