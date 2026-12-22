import FieldSelmerGood
import Descent
import UpperCount

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain TauCeti WeierstrassCurve
namespace TwoMarked.FieldSelmer
open Selmer.Descent
attribute [-instance] DivisionRing.toRatAlgebra in
section
attribute [local instance 10] DivisionRing.toRatAlgebra
variable (K : Type) [Field K] [NumberField K]

/-- The Galois restriction bound for integral models, stated directly
on roots of the division cubic. -/
theorem cubic_bound (E : WeierstrassCurve ℤ) (τ : embeddings ℚ)
    [hE : (E⁄ℚ).IsElliptic] (hΔ : E.Δ ≠ 0)
    (hd : Module.finrank ℚ K = 3)
    (hQ : ∀ x : ℚ, ¬(E⁄ℚ).twoTorsionPolynomial.toPoly.IsRoot x)
    (z : K) (hz : ((E⁄ℚ)⁄K).twoTorsionPolynomial.toPoly.IsRoot z) :
    Nat.card ((E⁄ℚ).selmerGroup τ 2) ≤
      2 ^ (3 * (1+(badN E).primeFactors.card)) * h₂ K := by
  have hK := ((E⁄ℚ)⁄K).isUnit_Δ.ne_zero
  obtain ⟨y,hy,h2⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff
    (W := ((E⁄ℚ)⁄K).toAffine) (by infer_instance) hK z).mp hz
  let T : torsion K ((E⁄ℚ)⁄K) := ⟨Affine.Point.some _ _ hy,
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [two_nsmul]; exact h2)⟩
  have ht : T ≠ 0 := fun h => Affine.Point.some_ne_zero hy (congrArg Subtype.val h)
  apply cohomology_bound K E τ hΔ hd _ ht
  rintro ⟨(_ | ⟨u,v,huv⟩), h⟩
  · rfl
  · exfalso
    apply hQ u
    apply Affine.Point.isRoot_twoTorsionPolynomial_of_add_self huv
    have := AddSubgroup.torsionBy.nsmul_iff.mp h
    rwa [two_nsmul] at this

/-- The quotient used by this paper injects into the cohomological
Selmer group with only the finite-place conditions. -/
theorem compare_card {x : Label} (hΔ : (model x).Δ ≠ 0) :
    Selmer.order x ≤ Nat.card ((curve x).selmerGroup atPlace 2) := by
  let : (curve x).IsElliptic := elliptic hΔ
  let : Finite ((curve x).selmerGroup atPlace 2) := (curve x).finite_selmerGroup 2 atPlace
  unfold Selmer.order Selmer.Sel₂
  rw [← compare_ker]
  exact Nat.card_le_card_of_injective _ (QuotientAddGroup.kerLift_injective (Selmer.Descent.compare x))

/-- Pointwise two-descent bound. For any cubic field containing a
root, the only non-elementary factor is the 2-torsion of its class group. -/
theorem label_bound (hd : Module.finrank ℚ K = 3) {x : Label} (hn : ¬UpperBound.Reducible x)
    (hΔ : (model x).Δ ≠ 0) (z : K) (hz : UpperBound.cubic x z = 0) :
    Selmer.order x ≤ 2 ^ (3*(1+(2*(model x).Δ.natAbs).primeFactors.card)) * h₂ K := by
  let : ((model x)⁄ℚ).IsElliptic := elliptic hΔ
  refine (compare_card hΔ).trans (cubic_bound K (model x) atPlace hΔ hd ?_ z ?_)
  · intro y hy
    apply hn
    refine ⟨y,?_⟩
    rw [Polynomial.IsRoot.def,eval_toPoly_twoTorsionPolynomial] at hy
    simp only [baseChange,WeierstrassCurve.map,b₂,b₄,b₆,model,third,UpperBound.cubic,
        algebraMap_int_eq,eq_intCast] at hy ⊢
    push_cast at *
    linear_combination hy / 4
  · rw [Polynomial.IsRoot.def,eval_toPoly_twoTorsionPolynomial]
    simp only [baseChange,WeierstrassCurve.map,b₂,b₄,b₆,model,third,UpperBound.cubic,
        algebraMap_int_eq,eq_intCast,map_intCast] at hz ⊢
    push_cast at *
    linear_combination 4 * hz

end
end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.label_bound
