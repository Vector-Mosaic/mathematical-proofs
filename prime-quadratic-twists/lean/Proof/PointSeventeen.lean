import RankWitness
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# A rational point of infinite order on the twist by 17

The short integral model of X₀(11) has coefficients −13392 and
−1080432. On its twist by 17 the point (3009, 101439) is rational.
The prime 13 divides the ordinate and does not divide the discriminant.
-/

noncomputable section
namespace PrimeTwists.Eleven
open WeierstrassCurve
open scoped Classical WeierstrassCurve

def twistModel : WeierstrassCurve ℤ := shortCurve (-3870288) (-5308162416)

theorem model_order (h : (twistModel.baseChange ℚ).toAffine.Nonsingular 3009 101439) :
    addOrderOf (Affine.Point.some _ _ h) = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro ht
  have : twistModel.IsShortNF := by unfold twistModel; infer_instance
  have hd := y_eq_zero_or_sq_dvd_Δ_of_torsion h ht
    (x₀ := 3009) (y₀ := 101439) (by norm_num) (by norm_num)
  have hx : (13 : ℤ) ∣ 101439 := by decide
  have hn : ¬ (13 : ℤ) ∣ twistModel.Δ := by decide +kernel
  exact hn (hx.trans (dvd_pow_self _ (by decide : 2 ≠ 0) |>.trans (hd.resolve_left (by decide))))

theorem rank17 {B : ShortCurve} (ha : B.a = -13392) (hb : B.b = -1080432) :
    0 < (B.twist 17 (by norm_num)).rank := by
  let T := B.twist 17 (by norm_num)
  have hns : T.model.toAffine.Nonsingular 3009 101439 := by
    rw [ShortCurve.nonsingular_iff]
    norm_num [T, ShortCurve.twist, ha, hb]
  refine Varying.rank_of_nontorsion T (.some _ _ hns) ?_
  have he : T.model = twistModel.baseChange ℚ := by
    apply WeierstrassCurve.ext <;> norm_num [T, ShortCurve.model, ShortCurve.twist, ha, hb,
      twistModel, shortCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have aux (W : WeierstrassCurve ℚ) (hw : W = twistModel.baseChange ℚ)
      (hn : W.toAffine.Nonsingular 3009 101439) :
      addOrderOf (Affine.Point.some _ _ hn) = 0 := by
    subst W
    exact model_order hn
  exact aux _ he hns

#print axioms model_order
#print axioms rank17
end PrimeTwists.Eleven
