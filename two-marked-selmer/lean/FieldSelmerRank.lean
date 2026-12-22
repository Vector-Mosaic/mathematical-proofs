import ComponentShort
import FieldSelmer
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain TauCeti WeierstrassCurve
namespace TwoMarked.FieldSelmer

open Component

theorem short_eq (a b : ℤ) : short (a:ℚ) (b:ℚ) = (short a b)⁄ℚ := by
  simp [short,baseChange,WeierstrassCurve.map]

attribute [-instance] DivisionRing.toRatAlgebra in
section
attribute [local instance 10] DivisionRing.toRatAlgebra

/-- The ordinary rank is bounded by finite-place descent. -/
theorem rank_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (τ : embeddings ℚ) :
    2 ^ Module.finrank ℤ E.toAffine.Point ≤ Nat.card (E.selmerGroup τ 2) := by
  let : AddGroup.FG E.toAffine.Point := Affine.fg_point_of_numberField
  let : Finite (E.selmerGroup τ 2) := E.finite_selmerGroup 2 τ
  let f := nsmulAddMonoidHom (α := E.toAffine.Point) 2
  have hk : f.ker = torsion ℚ E := by
    ext x
    simp only [f,AddMonoidHom.mem_ker,torsion,AddSubgroup.torsionBy.nsmul_iff]
    rfl
  let : Finite f.ker := by
    rw [hk]
    exact Finite.of_injective _ (E.baseTorsionCoeff_injective 2)
  have hf := Nat.card_le_card_of_injective _
    (E.kummerSelmerMap_injective τ (m := 2) (by norm_num))
  rw [← AddSubgroup.index_eq_card, AddSubgroup.index_range_nsmul_of_fg] at hf
  exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := f.ker))).trans hf

/-- Rank bound for a nonsingular integral short model having irreducible
division cubic. -/
theorem short_bound (K : Type) [Field K] [NumberField K] (hd : Module.finrank ℚ K = 3)
    (a b : ℤ) (hn : ¬∃ x : ℚ, x^3 + a*x + b = 0)
    (hΔ : (short a b).Δ ≠ 0) (z : K) (hz : z^3 + a*z + b = 0) :
    2 ^ Module.finrank ℤ (short (a:ℚ) (b:ℚ)).toAffine.Point ≤
      2 ^ (3 * (1+(2*(short a b).Δ.natAbs).primeFactors.card)) * h₂ K := by
  let : ((short a b)⁄ℚ).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hΔ
  rw [short_eq]
  refine (rank_le _ (localEmb ℚ)).trans
    (cubic_bound K (short a b) _ hΔ hd ?_ z ?_)
  · intro x hx
    apply hn
    refine ⟨x,?_⟩
    rw [Polynomial.IsRoot.def,eval_toPoly_twoTorsionPolynomial] at hx
    simp only [baseChange, WeierstrassCurve.map, b₂,b₄,b₆,short,
        algebraMap_int_eq,eq_intCast] at hx
    push_cast at hx
    linear_combination hx / 4
  · rw [Polynomial.IsRoot.def,eval_toPoly_twoTorsionPolynomial]
    simp only [baseChange, WeierstrassCurve.map, b₂,b₄,b₆,short,
        algebraMap_int_eq,eq_intCast,map_intCast]
    push_cast
    linear_combination 4 * hz

end
end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.short_bound
