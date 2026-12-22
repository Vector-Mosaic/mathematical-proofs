import OrbitGeometric

/-! Functoriality of the label and its associated elliptic curve. -/

noncomputable section
namespace TwoMarked.Orbit
open Matrix hiding J

section
variable {K L : Type} [CommRing K] [CommRing L]

theorem map_J (φ : K →+* L) : φ.mapMatrix J = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem map_gram (φ : K →+* L) (B : Mat K) :
    φ.mapMatrix (gram B) = gram (φ.mapMatrix B) := by
  have ht : φ.mapMatrix Bᵀ = (φ.mapMatrix B)ᵀ := rfl
  simp only [gram, map_mul, map_J, ht]

end

variable {K L : Type} [Field K] [Field L]

theorem map_label (φ : K →+* L) (B : Mat K) :
    label (φ.mapMatrix B) =
     (φ (label B).1, φ (label B).2.1, φ (label B).2.2.1, φ (label B).2.2.2) := by
  rw [label, ← map_gram, ← RingHom.map_det, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  simp only [label, recover, Polynomial.coeff_map, map_sub, map_neg, map_mul,
    map_div₀, map_pow, map_ofNat]

theorem map_label_of_eq (φ : K →+* L) {B : Mat K} {a b r s : K}
    (he : label B = (a,b,r,s)) : label (φ.mapMatrix B) = (φ a,φ b,φ r,φ s) := by
  rw [map_label, he]

theorem map_weier (φ : K →+* L) (a b r s : K) :
    (weier a b r s).map φ = weier (φ a) (φ b) (φ r) (φ s) := by
  ext <;> simp [weier]

theorem map_weier_delta (φ : K →+* L) (a b r s : K) :
    φ (weier a b r s).Δ = (weier (φ a) (φ b) (φ r) (φ s)).Δ := by
  rw [← WeierstrassCurve.map_Δ, map_weier]

end TwoMarked.Orbit

