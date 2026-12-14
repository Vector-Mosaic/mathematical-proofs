import HDual
import ECGoodExists
import HList

/-!
# Nonintegral j persists under cyclic quotients

If the target had integral invariant, choose a good model for it and
apply the good quotient construction to the dual isogeny. This gives
a good equation for the original curve, contradicting its invariant.
-/

noncomputable section
namespace PrimeTwists.Hecke

open TauCeti Isogeny WeierstrassCurve Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

private theorem j_congr {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]
    (h : W = V) : W.j = V.j := by
  subst V
  rfl

/-- The invariant of a good model lies in the valuation subring. -/
theorem good_j_le_one {s : Fibre B p} (M : Good s) : s.v M.W.j ≤ 1 := by
  let D := integralModel s.v.valuationSubring M.W
  have he : D.map (algebraMap s.v.valuationSubring Tate.K) = M.W := baseChange_integralModel_eq _ _
  rw [← j_congr he, map_j]
  exact D.j.property

/-- A degree-p isogeny preserves nonintegrality of the j-invariant at p. -/
theorem bad_of_degree_p (s : Fibre B p) (hp : 3 < p)
    {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = p) (hb : 1 < s.v W.j) :
    1 < s.v V.j := by
  by_contra! h
  obtain ⟨M,e,he⟩ := good_exists s hp V h
  have hdeg : (φ.dual.comp e.dual).degree = p := by
    rw [degree_comp, degree_dual, degree_dual, hd, he, mul_one]
  obtain ⟨N,f,hf,_⟩ := quotient_preserves_reduction M (φ.dual.comp e.dual) hdeg
  obtain ⟨C,hC,_⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one f hf
  have hj : W.j = N.W.j := (variableChange_j W C).symm.trans (j_congr hC)
  exact hb.not_ge (by rw [hj]; exact good_j_le_one N)

/-- In particular the cyclic quotient by a point of order p has nonintegral j. -/
theorem bad_quotient (s : Fibre B p) (hp : 3 < p) (W : WeierstrassCurve Tate.K)
    [W.IsElliptic] (U : W.toAffine.Point) (h : addOrderOf U = p)
    (hb : 1 < s.v W.j) : 1 < s.v (quotient W U h).j :=
  bad_of_degree_p s hp (projection W U h) (projection_degree W U h) hb

#print axioms bad_of_degree_p
#print axioms bad_quotient

end PrimeTwists.Hecke
