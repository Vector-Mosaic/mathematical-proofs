import Mask
import GeometricSieveBad
import SingularFlagsChange

/-! # The geometric sieve is well defined on integral orbits

The differential transforms with the whole factor. In particular we
need no individual determinant-one restriction on the four matrices.
-/

noncomputable section
open TwoMarked.Orbit TwoMarked.Glue TwoMarked.SingularFlags
namespace TwoMarked.Mask

variable {F : Type} [Field F]

theorem delta_smul (g : G F) (B : Mat F) : delta (g • B) = delta B := by
  obtain ⟨v,rfl⟩ := project_surjective g
  rw [project_smul,G'.smul_def,delta_transform,v.property,one_pow,one_mul]

theorem smooth_smul (g : G F) (B : Mat F) : Smooth (g • B) ↔ Smooth B := by
  have h (u : G F) (A : Mat F) : Smooth A → Smooth (u • A) := by
    obtain ⟨v,rfl⟩ := project_surjective u
    exact smooth_transform_of_factor v.property
  exact ⟨fun hs => by simpa only [inv_smul_smul] using h g⁻¹ _ hs,h g B⟩

theorem exceptional_smul (g : G F) (B : Mat F) :
    GeometricSieve.Exceptional (g • B) ↔ GeometricSieve.Exceptional B := by
  rw [GeometricSieve.Exceptional, GeometricSieve.Exceptional, delta_smul, smooth_smul]

theorem exceptional_iff {o : IntegralOrbit} {A : Mat ℤ} (he : integralOrbit A = o)
    (p : ℕ) [Fact p.Prime] :
    exceptional o p ↔ GeometricSieve.Exceptional ((Int.castRingHom (ZMod p)).mapMatrix A) := by
  obtain ⟨u,rfl⟩ := integralOrbit_eq.mp (he.trans (integralOrbit_out o).symm)
  rw [G.map_smul,exceptional_smul]
  rfl

@[simp] theorem exceptional_mk (A : Mat ℤ) (p : ℕ) [Fact p.Prime] :
    exceptional (integralOrbit A) p ↔
      GeometricSieve.Exceptional ((Int.castRingHom (ZMod p)).mapMatrix A) :=
  exceptional_iff rfl p

end TwoMarked.Mask

#print axioms TwoMarked.Mask.exceptional_iff

