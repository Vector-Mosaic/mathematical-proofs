import TransferenceModel
import GlueWeights
import TwoMarked

/-! # Smooth reduction in the scaled integral model excludes the cusp -/

noncomputable section
namespace TwoMarked.SingularFlags
open Orbit Glue
variable {B : Mat ℤ} {x : Label} {M : ℤ} {p : ℕ}

theorem integral_label
    (hl : label (rationalize B) = dilate (M:ℚ) ((x.1:ℚ),x.2.1,x.2.2.1,x.2.2.2)) :
    scaled B = dilate (12*M) x := by
  have h := map_scaled (Int.castRingHom ℚ) B
  change scaled (rationalize B) = _ at h
  rw [scaled_label, hl] at h
  simp only [dilate, Prod.mk.injEq, Int.coe_castRingHom] at h
  ext
  · apply Int.cast_injective (α:=ℚ)
    simp only [dilate, Int.cast_mul, Int.cast_ofNat]
    rw [← h.1]
    ring
  · apply Int.cast_injective (α:=ℚ)
    simp only [dilate, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← h.2.1]
    ring
  · apply Int.cast_injective (α:=ℚ)
    simp only [dilate, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← h.2.2.1]
    ring
  · apply Int.cast_injective (α:=ℚ)
    simp only [dilate, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← h.2.2.2]
    ring

theorem integral_delta
    (hl : label (rationalize B) = dilate (M:ℚ) ((x.1:ℚ),x.2.1,x.2.2.1,x.2.2.2)) :
    D B = 256*M^12*(model x).Δ := by
  have h := scaled_relation B
  rw [integral_label hl, dilate_delta, show curveOf x = model x by rfl] at h
  change delta B = _
  apply mul_left_cancel₀ (show (12:ℤ)^12 ≠ 0 by norm_num)
  rw [← h]
  ring

theorem nodal_c4 [Fact p.Prime] (hp : 3 < p)
    (hl : label (rationalize B) = dilate (M:ℚ) ((x.1:ℚ),x.2.1,x.2.2.1,x.2.2.2))
    (hs : Smooth ((Int.castRingHom (ZMod p)).mapMatrix B)) :
    ¬ p ∣ (model x).c₄.natAbs := by
  have hn (a : ℕ) (ha : 0 < a) (ha' : a < p) : (a:ZMod p) ≠ 0 :=
    fun h => ha'.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hu := c4_unit _ hs (by simpa using hn 2 (by decide) (by omega))
    (by simpa using hn 3 (by decide) hp)
  intro hh
  apply hu
  rw [← map_curveOf, WeierstrassCurve.map_c₄, integral_label hl, dilate_c4,
    show curveOf x = model x by rfl, map_mul]
  obtain ⟨k,hk⟩ := Int.natCast_dvd.mpr hh
  rw [hk,map_mul,map_natCast,ZMod.natCast_self,zero_mul,mul_zero]

end TwoMarked.SingularFlags
