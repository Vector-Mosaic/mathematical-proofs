import DescentStrictOrbit
import UpperOrbit

/-! # Rational stabilizers

The descent from the full geometric stabilizer to rational two-torsion
does not require the tensor to be soluble at every place.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} {B : Orbit.Mat ℚ}

theorem trivial_labeled (hd : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x)
    (hi : ¬ UpperBound.Reducible x) (hb : Orbit.label B = data ℚ x)
    (g : Orbit.G ℚ) (he : g • B = B) : g = 1 := by
  have hs := UpperBound.separate_of_distinct hr
  let S := stabilizer x hd hs
  obtain ⟨u,hu⟩ := (Orbit.smooth_fiber (delta K hd) (separate K hs)).mp (label_coeff K hb)
  change u • base x = liftMatrix B at hu
  have hfix (σ : G) : S.datum.χ σ (u • S.datum.base) = u • S.datum.base := by
    change Orbit.χ ℚ σ (u • base x) = u • base x
    rw [hu]
    exact (Orbit.χ_fixed_iff ℚ _).mpr ⟨B,rfl⟩ σ
  obtain ⟨f,hf⟩ := S.datum.exists_representative u hfix
  have hm : Orbit.G.map (algebraMap ℚ K) g • (u • S.datum.base) = u • S.datum.base := by
    change _ • (u • base x) = u • base x
    rw [hu,← liftMatrix_action,he]
  apply Orbit.G.map_injective _ (algebraMap ℚ K).injective
  rw [map_one]
  apply S.datum.trivial_stabilizer hf _ ((Orbit.γ_fixed_iff ℚ _).mpr ⟨g,rfl⟩) hm
  intro a ha
  obtain ⟨P,hP⟩ := fixed_geo ℚ (x := x) a.val fun σ => congrArg Subtype.val (ha σ)
  have hp : P + P = 0 := by
    apply geo_injective ℚ x
    rw [map_add,hP,map_zero]
    exact a.property
  apply Subtype.ext
  rw [← hP, UpperBound.noTwo_of_irred hi P hp]
  rfl

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.trivial_labeled
