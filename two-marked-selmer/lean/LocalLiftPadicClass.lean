import LocalLiftClass
import ObstructionPlaces

/-! # A point-section representative over a completion

An arbitrary p-adic label can first be rescaled into the integral region.
Avoid the marked abscissas there and transport the generic point back.
This result does not require an integral representative for the original
(possibly nonintegral) label. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open WeierstrassCurve.Affine
variable {p : ℕ} [Fact p.Prime] {a b r s : ℚ_[p]}

lemma integral_model (a b r s : ℚ_[p]) :
    ∃ m : ℚ_[p], m ≠ 0 ∧ ‖m*a‖ ≤ 1 ∧ ‖m^3*b‖ ≤ 1 ∧ ‖m^2*r‖ ≤ 1 ∧ ‖m^2*s‖ ≤ 1 := by
  let M := max ‖a‖ (max ‖b‖ (max ‖r‖ ‖s‖))
  obtain ⟨t,ht,ht',hu⟩ := small_for p M
  let m := 16*t^2
  have h : m ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have h₁ : ‖m‖ ≤ 1 :=
    mul_le (by simpa using Padic.norm_int_le_one (p:=p) 16) (pow_le ht'.le 2)
  have hd (x : ℚ_[p]) (hx : ‖x‖ ≤ M) : ‖m*x‖ ≤ 1 := by
    rw [norm_inv] at hu
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx.trans hu.le) (norm_nonneg m)).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr h))
  refine ⟨m,h,hd a (le_max_left _ _),?_,?_,?_⟩
  · rw [pow_succ,mul_assoc]
    exact mul_le (pow_le h₁ 2) (hd b ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [sq,mul_assoc]
    exact mul_le h₁ (hd r ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  · rw [sq,mul_assoc]
    exact mul_le h₁ (hd s ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))

theorem padic_rep (P : (E a b r s).toAffine.Point) : ∃ B, Represents P B := by
  by_cases hp : IsDouble P
  · exact ⟨_,Or.inl ⟨hp,rfl⟩⟩
  obtain ⟨m,hm,ha,hb,hr,hs⟩ := integral_model a b r s
  obtain ⟨X,Y,H,Q,hQ,hy,hx⟩ := marked_coset ha hb hr hs (scalePoint hm P)
  obtain ⟨x,rfl⟩ : ∃ x, X = m^2*x := ⟨_, (mul_div_cancel₀ X (pow_ne_zero 2 hm)).symm⟩
  obtain ⟨y,rfl⟩ : ∃ y, Y = m^3*y := ⟨_, (mul_div_cancel₀ Y (pow_ne_zero 3 hm)).symm⟩
  obtain ⟨R,rfl⟩ := (scalePoint_bijective (a:=a) (b:=b) (r:=r) (s:=s) hm).2 Q
  have ht : P + (R+R) = Point.some x y ((nonsingular_scaled hm).mp H) := by
    apply (scalePoint_bijective hm).1
    rw [scalePoint_add,scalePoint_add]
    exact hQ
  refine Obstruction.normalize_rep hp ht (right_ne_zero_of_mul hy) ?_
  intro he
  apply hx
  linear_combination m^6*he

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.padic_rep
