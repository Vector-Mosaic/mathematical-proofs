import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# The imaginary quadratic field of discriminant −23

Its class number is the number of primitive reduced forms. The kernel
counts the forms of discriminant −23, giving the degree condition at five.
-/

namespace PrimeTwists.Eleven

open TauCeti

theorem classNumber23 {K : Type*} [Field K] [NumberField K]
    (hk : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -23) :
    NumberField.classNumber K = 3 := by
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
    hk (n := 23) (by simpa using hd)]
  decide +kernel

theorem imag23 : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.discr K = -23 ∧ ¬ 5 ∣ NumberField.classNumber K := by
  have : Fact (¬ IsSquare (-23 : ℤ)) := ⟨fun hs =>
    (not_lt_of_ge hs.nonneg) (by decide)⟩
  let K := QuadraticAlgebra ℚ ((-23 : ℤ) : ℚ) 0
  have hk : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hd : NumberField.discr K = -23 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one
      (Int.squarefree_natAbs.mp (by decide : Nat.Prime 23).squarefree) (by decide)
  refine ⟨K, inferInstance, inferInstance, hk, hd, ?_⟩
  rw [classNumber23 hk hd]
  decide

#print axioms classNumber23
#print axioms imag23

end PrimeTwists.Eleven
