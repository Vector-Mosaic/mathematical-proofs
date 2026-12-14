import ECAway
import PrimeTwists.TwistDescent

/-!
# A uniform denominator for geometric torsion

On an integral equation the squared division polynomial has leading
coefficient m². Rescaling the original short equation once multiplies
the abscissa by the square of a common coefficient denominator.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private theorem integral_equation (C : WeierstrassCurve ℤ) (m : ℕ) (hm : m ≠ 0)
    (P : (C⁄Tate.K).toAffine.Point) (hP : m • P = 0) :
    _root_.IsIntegral ℤ ((m : Tate.K)^2 * P.xCoord) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, Point.xCoord_zero, mul_zero]
    exact isIntegral_zero
  have hroot := ((C⁄Tate.K).eval_ΨSq_eq_zero_iff_zsmul_eq_zero h (m : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))
  have hp : (C⁄Tate.K).ΨSq m = (C.ΨSq m).map (algebraMap ℤ Tate.K) := by
    rw [← map_ΨSq]
    rfl
  rw [hp, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
  have hi := isIntegral_leadingCoeff_smul _ _ hroot
  rw [C.leadingCoeff_ΨSq (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hm), Algebra.smul_def, map_pow,
    map_intCast, Int.cast_natCast] at hi
  exact hi

private theorem clear_coefficient (a : ℚ) (d k : ℕ) (ha : a.den ∣ d) :
    ∃ t : ℤ, (t : Tate.K) = (d : Tate.K) ^ (k+1) * algebraMap ℚ Tate.K a := by
  obtain ⟨c, rfl⟩ := ha
  refine ⟨((a.den * c : ℕ) : ℤ)^k * c * a.num, ?_⟩
  have hd : (a.den : Tate.K) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have h : algebraMap ℚ Tate.K a = (a : Tate.K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Tate.K) a
  rw [h, Rat.cast_def, pow_succ]
  push_cast
  field_simp

/-- The same nonzero integer D works for all orders and torsion points. -/
theorem integral_torsion (E : ShortCurve) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ (m : ℕ), m ≠ 0 → ∀ P : Tate.Points E.model, m • P = 0 →
      _root_.IsIntegral ℤ ((D : Tate.K) * (m : Tate.K)^2 * P.xCoord) := by
  let d := E.a.den * E.b.den
  have hd : d ≠ 0 := mul_ne_zero E.a.den_ne_zero E.b.den_ne_zero
  have hd' : (d : Tate.K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  obtain ⟨a, ha⟩ := clear_coefficient E.a d 3 (dvd_mul_right _ _)
  obtain ⟨b, hb⟩ := clear_coefficient E.b d 5 (dvd_mul_left _ _)
  let C : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩
  let c : VariableChange Tate.K := ⟨Units.mk0 (d : Tate.K) hd', 0, 0, 0⟩
  have he : E.model⁄Tate.K = c • (C⁄Tate.K) := by
    ext <;> simp [ShortCurve.model, C, c, WeierstrassCurve.baseChange, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, ha, hb]
    all_goals field_simp
  let e : Tate.Points E.model ≃+ (C⁄Tate.K).toAffine.Point :=
    (AddEquiv.cast (M := fun W : WeierstrassCurve Tate.K => W.toAffine.Point) he).trans
      (Point.addEquivVariableChange _ c)
  refine ⟨d^2, pow_ne_zero _ hd, ?_⟩
  intro m hm P hP
  have hx : (e P).xCoord = (d : Tate.K)^2 * P.xCoord := by
    rcases P with _ | ⟨x, y, h⟩
    · rw [← Point.zero_def, map_zero, Point.xCoord_zero, Point.xCoord_zero, mul_zero]
    unfold e
    rw [AddEquiv.trans_apply, AddEquiv.cast_apply, Point.cast_some he,
      Point.coe_addEquivVariableChange, Point.equivVariableChange_some, Point.xCoord_some,
      Point.xCoord_some]
    simp [c]
  have hi := integral_equation C m hm (e P) (by rw [← map_nsmul, hP, map_zero])
  rw [hx, ← mul_assoc, mul_comm ((m : Tate.K)^2)] at hi
  rw [Nat.cast_pow]
  exact hi

#print axioms integral_torsion

end PrimeTwists.ShaProof
