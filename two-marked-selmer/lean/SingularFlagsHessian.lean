import SingularFlagsChange

/-! In a singular chart the leading surviving quartic coefficient equals the
Hessian determinant. The other factor in the differential detects the pairs. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [CommRing K]


theorem centered_orient {B : Mat K} (h : Centered B) (i : Fin 4) :
    Centered (QuarticGap.orient B i) := by
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  fin_cases i <;> simp [Centered, QuarticGap.orient, swapPair, h0,h1,h2,h3,h4]

set_option maxHeartbeats 1500000 in
theorem hessian_eq {B : Mat K} (h : Centered B) :
    (hessian B).det = (firstQuartic B).c := by
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, hessian, Fin.succAbove, firstQuartic, discrQuad, qmid,
    leftQuad, quad, slice, unrow, vecMul, dotProduct, Fin.sum_univ_four,
    QuarticGap.row, coord, Matrix.det_fin_two, h0,h1,h2,h3,h4]
  ring

section
variable {F : Type} [Field F]

theorem aligned_of_centered {B : Mat F} (h : Centered B) : Aligned B :=
  fun i => centered_ab (centered_orient h i)

open Polynomial in
set_option maxHeartbeats 1000000 in
theorem cayley_derivative {B : Mat F} (h : Centered B) (D : Mat F) :
    (firstQuartic (line B D)).a.derivative.eval 0 =
      4 * B 1 1 * B 1 2 * B 0 3 * D 0 0 := by
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  simp [firstQuartic, discrQuad, qmid, leftQuad, quad, slice, unrow,
    vecMul, dotProduct, Fin.sum_univ_four, QuarticGap.row, coord, Matrix.det_fin_two,
    line, derivative_mul, derivative_pow, h0,h2,h3,h4]
  ring

theorem regular_factors {B : Mat F} (hc : Centered B) (hs : Smooth B) (i : Fin 4) :
    (quarticOf B i).c ≠ 0 ∧ (quarticOf B i).d^2 - 4*(quarticOf B i).c*(quarticOf B i).e ≠ 0 ∧
      QuarticGap.orient B i 1 1 ≠ 0 ∧ QuarticGap.orient B i 1 2 ≠ 0 ∧
      QuarticGap.orient B i 0 3 ≠ 0 := by
  obtain ⟨D,hD⟩ := hs.2
  rw [tangent_aligned (aligned_of_centered hc) D i,
    quarticOf, orient_line, cayley_derivative (centered_orient hc i)] at hD
  have h₁ := left_ne_zero_of_mul hD
  have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul h₁))
  exact ⟨by simpa using right_ne_zero_of_mul h₁, right_ne_zero_of_mul hD,
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h₂)),
    right_ne_zero_of_mul (left_ne_zero_of_mul h₂), right_ne_zero_of_mul h₂⟩

theorem pairs {B : Mat F} (hc : Centered B) (hs : Smooth B) : Pairs B := by
  obtain ⟨_,_,h11,h12,h03⟩ := regular_factors hc hs 0
  obtain ⟨_,_,h21,h22,_⟩ := regular_factors hc hs 1
  exact ⟨(regular_factors hc hs 2).2.2.2.2,h22,h21,h12,h11,h03⟩

theorem hessian_nonsingular {B : Mat F} (hc : Centered B) (hs : Smooth B) :
    (hessian B).det ≠ 0 := by
  rw [hessian_eq hc]
  exact (regular_factors hc hs 0).1

end

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.hessian_nonsingular
#print axioms TwoMarked.SingularFlags.pairs
