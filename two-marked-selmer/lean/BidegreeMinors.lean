import Bidegree

/-!
# The matrix of a short dual vector

A border of order two gives simultaneous divisibility of every minor,
including non-principal minors, by p^(2d-2). The argument is integral.
It uses neither passage to p-adic coordinates nor Cauchy–Binet.
-/

namespace TwoMarked.Bidegree

open Matrix

set_option maxHeartbeats 900000 in
theorem tangent_det_dvd {d : ℕ} (hd : 1 ≤ d) {p a : ℤ} (hp : p ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℤ) (X Y M N : Fin d → ℤ)
    (h : ∀ i j, p^2 ∣ A i j - (a * X i * Y j + p * (X i * N j + M i * Y j))) :
    p^(2*d-2) ∣ A.det := by
  choose w hw using h
  let W := Matrix.of w
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, a]
  let T : Matrix (Fin 2) (Fin 2) ℤ := !![-a, -1; -1, 0]
  let _ : Invertible S := ⟨T,
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [T, S, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [T, S, Matrix.mul_apply, Fin.sum_univ_two]⟩
  let B : Matrix (Fin 2) (Fin d) ℤ := Matrix.of fun i j => ![Y j, p * N j] i
  let C : Matrix (Fin d) (Fin 2) ℤ := Matrix.of fun i j => ![X i, p * M i] j
  let D : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => p^2 * W i j
  let F := Matrix.fromBlocks S B C D
  have hschur : D - C * ⅟S * B = A := by
    change D - C * T * B = A
    ext i j
    simp [D, C, T, B, W, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [hw i j]
  have hf : F.det = -A.det := by
    rw [show F = Matrix.fromBlocks S B C D from rfl, Matrix.det_fromBlocks₁₁, hschur]
    simp [S, Matrix.det_fin_two]
  let S' : Matrix (Fin 2) (Fin 2) ℤ := !![0, -p; -p, a]
  let B' : Matrix (Fin 2) (Fin d) ℤ := Matrix.of fun i j => ![Y j, N j] i
  let C' : Matrix (Fin d) (Fin 2) ℤ := Matrix.of fun i j => ![X i, M i] j
  let F' := Matrix.fromBlocks S' B' C' W
  let U := Matrix.diagonal (Sum.elim (![p, 1] : Fin 2 → ℤ) (fun _ : Fin d => (1:ℤ)))
  let V := Matrix.diagonal (Sum.elim (fun _ : Fin 2 => (1:ℤ)) (fun _ : Fin d => p))
  have he : U * F * U = V * F' * V := by
    ext i j
    simp only [U, V, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> simp [F, F', S, S']
    · fin_cases i <;> simp [F, F', B, B', mul_comm]
    · fin_cases j <;> simp [F, F', C, C', mul_comm]
    · simp only [F, F', D, Matrix.fromBlocks_apply₂₂, of_apply, Sum.elim_inr]
      ring
  have hu : U.det = p := by simp [U, det_diagonal, Fin.prod_univ_two]
  have hv : V.det = p^d := by simp [V, det_diagonal]
  have hz := congrArg Matrix.det he
  simp only [Matrix.det_mul, hu, hv, hf] at hz
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hp)).mp
  refine ⟨-F'.det, ?_⟩
  rw [← pow_add, show 2 + (2*d-2) = 2*d by omega, mul_comm 2 d, pow_mul]
  linarith


abbrev Slot := Fin 2 × Fin 2

def addIdx (i j : Fin 2) : Fin 3 := ⟨i.val + j.val, by omega⟩

def pairIdx (i j : Slot) : Coord := (addIdx i.1 j.1, addIdx i.2 j.2)

def asMatrix (z : Form) : Matrix Slot Slot ℤ := Matrix.of fun i j => z (pairIdx i j)

lemma symmetric (z : Form) : (asMatrix z).IsSymm := by
  ext i j
  simp [asMatrix, pairIdx, addIdx, add_comm]

lemma trace_eq (z : Form) : asMatrix z (0,0) (1,1) = asMatrix z (0,1) (1,0) := by rfl

def binary (x : ℤ) : Fin 2 → ℤ := ![1, x]
def tangent : Fin 2 → ℤ := ![0, 1]

lemma powers_sum (x : ℤ) (i j : Fin 2) :
    powers x (addIdx i j) = binary x i * binary x j := by
  fin_cases i <;> fin_cases j <;> norm_num [powers, addIdx, binary, pow_two]

lemma deriv_sum (x : ℤ) (i j : Fin 2) :
    deriv x (addIdx i j) = binary x i * tangent j + tangent i * binary x j := by
  fin_cases i <;> fin_cases j <;> norm_num [deriv, addIdx, binary, tangent, two_mul]

def L (x y : ℤ) (i : Slot) : ℤ := binary x i.1 * binary y i.2

def M (x y b c : ℤ) (i : Slot) : ℤ :=
  b * tangent i.1 * binary y i.2 + c * binary x i.1 * tangent i.2

lemma linear_matrix (p : ℕ) (x y a b c : ℤ) (i j : Slot) :
    asMatrix (linearVec p x y a b c) i j = a * L x y i * L x y j +
      (p:ℤ) * (L x y i * M x y b c j + M x y b c i * L x y j) := by
  simp only [asMatrix, of_apply, linearVec, valVec, dxVec, dyVec, pairIdx, powers_sum,
    deriv_sum, L, M]
  ring

lemma tangent_congruence {p R : ℕ} {x y : ℤ} {z : Form} (hz : z ∈ shortDual p x y R) :
    ∃ a b c : ℤ, ∀ i j : Slot, (p:ℤ)^2 ∣ asMatrix z i j -
      (a * L x y i * L x y j +
        (p:ℤ) * (L x y i * M x y b c j + M x y b c i * L x y j)) := by
  obtain ⟨a,b,c,he⟩ := (mem_dual.mp hz).2
  refine ⟨a,b,c,?_⟩
  intro i j
  rw [← linear_matrix, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, sub_eq_zero]
  exact congrFun he (pairIdx i j)

/-- Every d-by-d minor of the concrete short dual matrix, with arbitrary
rows and columns, has the claimed divisibility. -/
theorem short_minor_dvd {p R : ℕ} [NeZero p] {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y R) {d : ℕ} (hd : 1 ≤ d) (r s : Fin d → Slot) :
    (p:ℤ)^(2*d-2) ∣ ((asMatrix z).submatrix r s).det := by
  obtain ⟨a,b,c,h⟩ := tangent_congruence hz
  exact tangent_det_dvd hd (a:=a) (by exact_mod_cast NeZero.ne p : (p:ℤ) ≠ 0) _
    (L x y ∘ r) (L x y ∘ s) (M x y b c ∘ r) (M x y b c ∘ s)
    (fun i j => h (r i) (s j))

lemma radius_fourth {p : ℕ} (hp : 0 < p) : 10000 * (dualRadius p)^4 < p^6 := by
  have h : 1000 * dualRadius p ≤ p * (p.sqrt + 1) := Nat.mul_div_le _ _
  have hs := Nat.sqrt_le p
  have hl : (p.sqrt + 1)^2 ≤ 4*p := by
    have he : p.sqrt ≤ p := by nlinarith
    nlinarith
  have h1 := Nat.pow_le_pow_left h 4
  have h2 := Nat.mul_le_mul_left (p^4) (Nat.pow_le_pow_left hl 2)
  nlinarith [pow_pos hp 6]

/-- At the critical dual scale, every admissible matrix is singular. -/
theorem short_singular {p : ℕ} [NeZero p] {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y (dualRadius p)) : (asMatrix z).det = 0 := by
  let e : Slot ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  have hd := short_minor_dvd hz (by decide : 1 ≤ 4) e.symm e.symm
  rw [Matrix.det_submatrix_equiv_self] at hd
  have hr := radius_fourth (NeZero.pos p)
  have h := Matrix.det_le (A := asMatrix z) (abv := AbsoluteValue.abs)
    (x := (dualRadius p : ℤ)) (fun i j => (mem_dual.mp hz).1 (pairIdx i j))
  rw [show Fintype.card Slot = 4 by decide, AbsoluteValue.abs_apply, nsmul_eq_mul,
    show Nat.factorial 4 = 24 by decide] at h
  have hr' : (10000 : ℤ)*(dualRadius p:ℤ)^4 < (p:ℤ)^6 := by exact_mod_cast hr
  have h₁ : |(asMatrix z).det| < (p:ℤ)^6 := by norm_num at h; linarith [show 0 ≤ (dualRadius p:ℤ)^4 by positivity]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  change _ < ((p:ℤ)^6).natAbs
  have := abs_lt.mp h₁
  omega

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.short_minor_dvd
#print axioms TwoMarked.Bidegree.short_singular
