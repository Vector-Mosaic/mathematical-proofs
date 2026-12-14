import ECNormInj
import ECChar

/-!
# Degree of a CM endomorphism

The degree form on the identity and the CM generator has diagonal entries
1 and c. Evaluating on their sum determines the mixed coefficient.
The resulting quadratic form is the field norm in integral coordinates.
-/

namespace PrimeTwists.Elliptic
open TauCeti Isogeny
open scoped NumberField

variable {K : Type} [Field K] [IsAlgClosed K] {W : WeierstrassCurve K} [W.IsElliptic]

private theorem degree_coordinates {c : ℤ} (hc : 0 < c) (z : Endo W)
    (hz : z * z = z - (c : Endo W)) (x y : ℤ) :
    ((x • (1 : Endo W) + y • z).degree : ℤ) = x^2 + x*y + c*y^2 := by
  let Q := Hom.degreeForm W.toAffine W.toAffine
  have h1 : Q 1 = 1 := by
    change ((1 : Endo W).degree : ℤ) = 1
    rw [Hom.one_def, Hom.degree_id, Nat.cast_one]
  have hz' : Q z = c := by
    change (z.degree : ℤ) = c
    simpa using quadratic_degree hc z hz 0
  have hsum : Q (1 + z) = 2 + c := by
    change ((1 + z).degree : ℤ) = 2 + c
    rw [add_comm]
    simpa using quadratic_degree hc z hz (-1)
  have hp : Q.polarBilin 1 z = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hsum, h1, hz']
    ring
  change Q (x • 1 + y • z) = _
  rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.map_smul, QuadraticMap.map_smul, h1, hz', map_smul,
    map_smul, LinearMap.smul_apply, hp]
  simp only [smul_eq_mul]
  ring

/-- In an imaginary quadratic action, the degree agrees with the principal ideal norm. -/
theorem degree_norm {F : Canonical.Domain} (hc : 0 < F.c)
    (a : 𝓞 F.K →+* Endo W) (z : 𝓞 F.K) :
    (a z).degree = Ideal.absNorm (Ideal.span {z}) := by
  have hh : ((a z).degree : ℤ) = Algebra.norm ℤ z := by
    obtain ⟨t, rfl⟩ := F.order.symm.surjective z
    have he : a (F.order.symm t) = t.re • (1 : Endo W) + t.im • a F.theta := by
      conv_lhs => rw [← t.re_smul_add_im_smul, map_add, map_zsmul, map_zsmul,
        map_one, map_add, map_zsmul, map_zsmul, map_one]
      rfl
    rw [he, degree_coordinates hc _ (quadratic_action (F := F) a), Algebra.norm_eq_of_algEquiv,
      Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    ring
  rw [Ideal.absNorm_span_singleton, ← hh, Int.natAbs_natCast]

#print axioms degree_norm
end PrimeTwists.Elliptic
