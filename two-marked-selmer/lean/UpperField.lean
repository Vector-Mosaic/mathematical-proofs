import UpperFieldDiscr
import UpperCubic

/-! # Cubic fields of roots of the marked model

For each root z of the original irreducible cubic, the field ℚ(z) has
degree three. Any monic integral presentation of that field then yields
an explicit upper bound for its field discriminant. -/

noncomputable section
open scoped Classical NumberField Matrix
open NumberField Module IntermediateField Polynomial
namespace TwoMarked.UpperBound

/-- The original completed-square polynomial over ℚ. -/
def equation (x : Label) : Cubic ℚ :=
  ⟨1,(x.1 : ℚ)^2/4,(model x).a₄+(x.1*x.2.1 : ℚ)/2,(model x).a₆+(x.2.1 : ℚ)^2/4⟩

theorem eval_equation {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    (x : Label) (z : K) : aeval z (equation x).toPoly = cubic x z := by
  simp only [equation, model, third, Cubic.toPoly, map_add, map_mul, map_pow, aeval_X, aeval_C]
  unfold cubic third
  push_cast
  simp only [map_intCast,map_ofNat]
  ring

theorem equation_degree (x : Label) : (equation x).toPoly.natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

theorem equation_irreducible {x : Label} (h : ¬ Reducible x) :
    Irreducible (equation x).toPoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [equation_degree]
    decide
  intro z hz
  apply h
  refine ⟨z, ?_⟩
  rw [← eval_equation, aeval_def]
  exact hz

theorem exists_root (x : Label) : ∃ z : AlgebraicClosure ℚ, cubic x z = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (equation x).toPoly (by rw [Cubic.degree_of_a_ne_zero (by exact one_ne_zero)]; norm_num)
  exact ⟨z, (eval_equation x z).symm.trans hz⟩

theorem root_degree {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    {x : Label} (h : ¬ Reducible x) {z : K} (hz : cubic x z = 0) :
    finrank ℚ ℚ⟮z⟯ = 3 := by
  have hm : (equation x).toPoly.Monic := Cubic.monic_of_a_eq_one rfl
  have he := (eval_equation x z).trans hz
  have hi : IsIntegral ℚ z := ⟨_,hm,he⟩
  rw [IntermediateField.adjoin.finrank hi,
    ← minpoly.eq_of_irreducible_of_monic (equation_irreducible h) he hm,
    equation_degree]

/-- Number field instance specific to a simple subfield of the closure. -/
scoped instance rootNumberField (z : AlgebraicClosure ℚ) : NumberField ℚ⟮z⟯ :=
  NumberField.of_module_finite ℚ _

theorem root_presentation {x : Label} {P : Cubic ℤ} (hP : Presents x P)
    {z : AlgebraicClosure ℚ} (hz : cubic x z = 0) :
    ∃ u : ℚ⟮z⟯, aeval u P.toPoly = 0 ∧ ℚ⟮u⟯ = ⊤ := by
  obtain ⟨u,hu,he⟩ := hP.2 z hz
  have hmem : u ∈ ℚ⟮z⟯ := by rw [he]; exact mem_adjoin_simple_self _ _
  let t : ℚ⟮z⟯ := ⟨u,hmem⟩
  refine ⟨t,?_,?_⟩
  · let f := ℚ⟮z⟯.val.restrictScalars ℤ
    apply f.injective
    change f (aeval t P.toPoly) = f 0
    rw [← aeval_algHom_apply f, map_zero]
    exact hu
  · apply lift_injective ℚ⟮z⟯
    rw [lift_adjoin_simple,lift_top]
    exact he.symm

theorem cubic_discr_ne (K : Type) [Field K] [NumberField K] (hK : finrank ℚ K = 3)
    (P : Cubic ℤ) (hm : P.a = 1) (u : K) (hroot : aeval u P.toPoly = 0)
    (hgen : ℚ⟮u⟯ = ⊤) : P.discr ≠ 0 := by
  obtain ⟨b,h₀,h₁,h₂⟩ := three_basis K hK u hgen
  have hb : (b : Fin 3 → K) = ![1,u,u^2] := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hd := Algebra.discr_not_zero_of_basis ℚ b
  rw [hb, power_discr K hK P hm u hroot hgen] at hd
  exact Int.cast_ne_zero.mp hd

theorem root_discr {x : Label} (hn : ¬ Reducible x) {P : Cubic ℤ} (hP : Presents x P)
    {z : AlgebraicClosure ℚ} (hz : cubic x z = 0) :
    (NumberField.discr ℚ⟮z⟯).natAbs ≤ P.discr.natAbs := by
  obtain ⟨u,hu,hgen⟩ := root_presentation hP hz
  have hK := root_degree hn hz
  exact Int.natAbs_le_of_dvd_ne_zero (cubic_discr _ hK P hP.1 u hu hgen)
    (cubic_discr_ne _ hK P hP.1 u hu hgen)

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.root_discr
