import SingularFlagsUniversal

/-! # Clearing the fixed denominators in the polynomial label -/

noncomputable section
namespace TwoMarked.SingularFlags

open Matrix Orbit QuarticGap

section Ring
variable {K L : Type} [CommRing K] [CommRing L]

/-- Recover the label scaled with weights (1,3,2,2) by the constant 12.
The formula uses only integral polynomial operations. -/
def scaled (B : Mat K) : Data K :=
  let q := (gram B).charpoly
  let t := q.coeff 3
  let v := t^2-4*q.coeff 2
  (-6*t, -18*t*v - 432*q.coeff 1, 6*v, 72*B.det-3*v)

def curveOf (x : Data K) : WeierstrassCurve K :=
  let r := x.2.2.1
  let s := x.2.2.2
  let u := -r-s
  ⟨x.1,0,x.2.1,r*s+r*u+s*u,-(r*s*u)⟩

theorem map_scaled (φ : K →+* L) (B : Mat K) :
    scaled (φ.mapMatrix B) =
      (φ (scaled B).1, φ (scaled B).2.1, φ (scaled B).2.2.1, φ (scaled B).2.2.2) := by
  rw [scaled, ← map_gram, ← RingHom.map_det, RingHom.mapMatrix_apply, charpoly_map]
  simp only [scaled, Polynomial.coeff_map, map_neg, map_sub, map_mul, map_pow, map_ofNat]

theorem map_curveOf (φ : K →+* L) (B : Mat K) :
    (curveOf (scaled B)).map φ = curveOf (scaled (φ.mapMatrix B)) := by
  rw [map_scaled]
  ext <;> simp [curveOf]

theorem dilate_delta (x : Data K) (m : K) :
    (curveOf (dilate m x)).Δ = m^12 * (curveOf x).Δ := by
  simp only [curveOf, dilate, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dilate_c4 (x : Data K) (m : K) :
    (curveOf (dilate m x)).c₄ = m^4 * (curveOf x).c₄ := by
  simp only [curveOf, dilate, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

end Ring

theorem scaled_label {K : Type} [Field K] [CharZero K] (B : Mat K) :
    scaled B = dilate 12 (label B) := by
  simp only [scaled,dilate,label,recover,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The relation has integral coefficients, so specialization covers
dual numbers as well as fields. -/
private theorem field_relation {K : Type} [Field K] [CharZero K] (B : Mat K) :
    256*(curveOf (scaled B)).Δ = 12^12 * delta B := by
  rw [scaled_label,dilate_delta]
  let d := label B
  have h : label B = (d.1,d.2.1,d.2.2.1,d.2.2.2) := rfl
  change 256*(12^12*(weier d.1 d.2.1 d.2.2.1 d.2.2.2).Δ) =
    12^12 * disc (quarticOf B 0)
  rw [disc_quarticOf h]
  ring

theorem scaled_relation {K : Type} [CommRing K] (B : Mat K) :
    256*(curveOf (scaled B)).Δ = 12^12 * delta B := by
  let R := MvPolynomial (Fin 4 × Fin 4) ℤ
  let M : Mat R := Matrix.of (fun i j => MvPolynomial.X (i,j))
  have hu : 256*(curveOf (scaled M)).Δ = 12^12 * delta M := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul, map_pow, map_ofNat, map_ofNat, ← WeierstrassCurve.map_Δ,
      map_curveOf, map_delta]
    exact field_relation _
  let φ : R →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun z => B z.1 z.2)
  have he : φ.mapMatrix M = B := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' (Int.castRingHom K) (fun z : Fin 4 × Fin 4 => B z.1 z.2) (i,j)
  have ha := congrArg φ hu
  rw [map_mul, map_mul, map_pow, map_ofNat, map_ofNat, ← WeierstrassCurve.map_Δ,
    map_curveOf, map_delta, he] at ha
  exact ha


theorem scaled_c_relation {K : Type} [CommRing K] (B : Mat K) :
    (1728*12^12)*delta B =
      256*((curveOf (scaled B)).c₄^3 - (curveOf (scaled B)).c₆^2) := by
  rw [← WeierstrassCurve.c_relation, mul_assoc, ← scaled_relation]
  ring

private theorem sq_zero {K : Type} [Field K] {x : DualNumber K} (hx : x.fst = 0) :
    x^2 = 0 := by
  rw [sq]
  apply TrivSqZeroExt.ext <;> simp [hx]

/-- A cusp cannot give a smooth point of the discriminant hypersurface.
A zero of c4 there forces c6 to vanish as well. Their first-order
variations then make no contribution to Δ. -/
theorem c4_unit {K : Type} [Field K] (B : Mat K) (hs : Smooth B)
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) : (curveOf (scaled B)).c₄ ≠ 0 := by
  intro h4
  obtain ⟨h, D, hd⟩ := hs
  have h256 : (256:K) ≠ 0 := by
    rw [show (256:K) = 2^8 by norm_num]
    exact pow_ne_zero _ h₂
  have h6 : (curveOf (scaled B)).c₆ = 0 := by
    have hc := scaled_c_relation B
    rw [h4,h,mul_zero,zero_pow (by decide : 3 ≠ 0),zero_sub] at hc
    exact (sq_eq_zero_iff).mp (neg_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left h256))
  let φ := (TrivSqZeroExt.fstHom K K K).toRingHom
  have he : φ.mapMatrix (jet B D) = B := rfl
  have h4' : (curveOf (scaled (jet B D))).c₄.fst = 0 := by
    change φ (curveOf (scaled (jet B D))).c₄ = 0
    rw [← WeierstrassCurve.map_c₄, map_curveOf, he, h4]
  have h6' : (curveOf (scaled (jet B D))).c₆.fst = 0 := by
    change φ (curveOf (scaled (jet B D))).c₆ = 0
    rw [← WeierstrassCurve.map_c₆, map_curveOf, he, h6]
  have hu : IsUnit (1728*12^12 : DualNumber K) := by
    have hn : (1728*12^12 : K) ≠ 0 := by
      rw [show (1728:K) = 2^6*3^3 by norm_num, show (12:K) = 2^2*3 by norm_num]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h₂) h₃))
    simpa only [map_mul, map_pow, map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map (TrivSqZeroExt.inlHom K K)
  have hδ : delta (jet B D) = 0 := by
    apply hu.mul_left_cancel
    rw [scaled_c_relation, pow_succ _ 2, sq_zero h4', sq_zero h6',zero_mul,sub_zero,
      mul_zero, mul_zero]
  exact hd (by rw [tangent,hδ]; rfl)

end TwoMarked.SingularFlags
