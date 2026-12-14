import ThirtyTwo
import ECValueLift
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# The points above 5/4 on the congruent number curve

The rational point (25/4, 75/8) on the twist by five has nonintegral
abscissa, so Nagell–Lutz excludes torsion. Untwisting gives one point
above 5/4. The two points above that abscissa are negatives of each other
and both are real. The signed projection for −3 is therefore doubling.
-/

noncomputable section
namespace PrimeTwists.Congruent
open WeierstrassCurve WeierstrassCurve.Affine Elliptic.Specialize
open scoped Classical WeierstrassCurve ComplexConjugate

private theorem twist_infinite (W : WeierstrassCurve ℚ)
    (he : W = (shortCurve (-25 : ℤ) 0).baseChange ℚ)
    (h : W.toAffine.Nonsingular (25 / 4) (75 / 8)) :
    addOrderOf (Point.some _ _ h) = 0 := by
  subst W
  rw [addOrderOf_eq_zero_iff]
  intro ht
  obtain ⟨x, _, hx, _⟩ := lutz_nagell (-25) 0 h ht
  have h4 : x * 4 = 25 := by
    exact_mod_cast (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).mp hx
  omega

private theorem witness :
    ∃ Q : Tate.Points E.model, Q.xCoord = 5 / 4 ∧ addOrderOf Q = 0 := by
  have hd : ((5 : ℤ) : ℚ) ≠ 0 := by norm_num
  let B := E.twist (5 : ℤ) hd
  have he : B.model = (shortCurve (-25 : ℤ) 0).baseChange ℚ := by
    apply WeierstrassCurve.ext <;>
      norm_num [B, E, ShortCurve.model, ShortCurve.twist, shortCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hn : B.model.toAffine.Nonsingular (25 / 4) (75 / 8) := by
    rw [ShortCurve.nonsingular_iff]
    norm_num [B, E, ShortCurve.twist]
  let P := Point.some _ _ hn
  obtain ⟨q⟩ := QuadraticAction.exists (by decide : (5 : ℤ) ≠ 0)
  let e := Tate.twistEquiv E hd q
  refine ⟨e (Tate.rational B.model P), ?_, ?_⟩
  · have hP : Tate.rational B.model P =
        Point.some (algebraMap ℚ Tate.K (25 / 4)) (algebraMap ℚ Tate.K (75 / 8))
          ((map_nonsingular B.model.toAffine (algebraMap ℚ Tate.K).injective _ _).mpr hn) := rfl
    unfold e
    erw [hP, Tate.twistEquiv_some E hd q, Point.xCoord_some, inv_pow, q.square]
    norm_num [map_ofNat]
  · exact (addOrderOf_injective e.toAddMonoidHom e.injective _).trans
      ((addOrderOf_injective _ (Tate.rational_injective B.model) P).trans (twist_infinite _ he hn))

private theorem five_ne (P : (E.model⁄ℂ).toAffine.Point) (hx : P.xCoord = 5 / 4) : P ≠ 0 := by
  rintro rfl
  norm_num at hx

/-- Either sign of the ordinate gives a point of infinite order. -/
theorem five_point (P : (E.model⁄ℂ).toAffine.Point) (hx : P.xCoord = 5 / 4) :
    addOrderOf P = 0 := by
  obtain ⟨Q,hQ,ho⟩ := witness
  have he : (embed E Q).xCoord = 5 / 4 := by
    have hm : (embed E Q).xCoord = Tate.embedding Q.xCoord := by
      cases Q
      · exact (map_zero Tate.embedding).symm
      · rfl
    rw [hm, hQ, map_div₀, map_ofNat, map_ofNat]
  have hi := (addOrderOf_injective (embed E) (embed_injective E) Q).trans ho
  rcases Point.eq_or_eq_neg_of_xCoord_eq (five_ne P hx) (five_ne _ he) (hx.trans he.symm)
    with hp | hp
  · exact hp ▸ hi
  · rw [hp, addOrderOf_neg, hi]

/-- The two possible ordinates are real. -/
theorem five_real (P : (E.model⁄ℂ).toAffine.Point) (hx : P.xCoord = 5 / 4) :
    conj P.yCoord = P.yCoord := by
  have hy : P.yCoord ^ 2 = 45 / 64 := by
    have he := (Point.nonsingular_coords (five_ne P hx)).1
    rw [equation_iff, hx] at he
    norm_num [E, ShortCurve.model, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.toAffine] at he
    exact he
  have hr : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs : P.yCoord ^ 2 = (3 * ((Real.sqrt 5 : ℝ) : ℂ) / 8)^2 := by
    rw [hy, div_pow, mul_pow, hr]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> simp [h, map_ofNat]

/-- Complex conjugation fixes the geometric point under the chosen embedding. -/
theorem five_fixed (Y : Tate.Points E.model) (h : (embed E Y).xCoord = 5 / 4) :
    Tate.act E.model cc Y = Y := by
  have hy := five_real (embed E Y) h
  rcases Y with _ | ⟨x,y,hxy⟩
  · rfl
  change Tate.embedding x = 5 / 4 at h
  change conj (Tate.embedding y) = Tate.embedding y at hy
  change Point.map cc.toAlgHom (Point.some _ _ hxy) = _
  rw [Point.map_some, Point.some.injEq]
  constructor
  · apply Tate.embedding.injective
    change Tate.embedding (Tate.conjugation Tate.embedding x) = _
    rw [Tate.conjugation_apply, h]
    norm_num [map_ofNat]
  · exact Tate.embedding.injective ((Tate.conjugation_apply _ y).trans hy)

/-- The −3 signed projection is twice the original point and has infinite order. -/
theorem five_seed (Y : Tate.Points E.model) (h : (embed E Y).xCoord = 5 / 4) :
    addOrderOf (Y - (-3 : ℤ).sign • Tate.act E.model cc Y) = 0 := by
  have hi := (addOrderOf_injective (embed E) (embed_injective E) Y).symm.trans (five_point _ h)
  rw [five_fixed Y h, show (-3 : ℤ).sign = -1 by decide, neg_one_smul, sub_neg_eq_add,
    ← two_nsmul, addOrderOf_nsmul' Y two_ne_zero, hi, Nat.zero_div]

#print axioms five_point
#print axioms five_real
#print axioms five_fixed
#print axioms five_seed

end PrimeTwists.Congruent
