import OrbitCocycle
import OrbitCoverFixed

/-! The solubility criterion over every characteristic-zero field.
The chosen action on points need only agree with the Galois action
in the two explicit charts of the zero-section cover. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit.Cover
variable {F : Type} [Field F] [CharZero F]
local notation "E" => AlgebraicClosure F
local notation "GalF" => AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

theorem soluble_iff {a b r s : E} (hd : (weier a b r s).Δ ≠ 0)
    {B : Mat F} {g : G E} (hg : g • B0 a b r s = (algebraMap F E).mapMatrix B)
    (ρ : (GalF) → (weier a b r s).toAffine.Point →+ (weier a b r s).toAffine.Point)
    (hρ : ∀ σ P, change σ.toAlgHom.toRingHom (encode P) = encode (ρ σ P))
    (t : (GalF) → (weier a b r s).toAffine.Point)
    (ht : ∀ σ, t σ + t σ = 0)
    (h : ∀ σ, γ F σ g = g * inclusion (t σ) (ht σ)) :
    LocalLift.Soluble B ↔ ∃ P, ∀ σ, t σ = ρ σ P - P := by
  obtain ⟨f,rfl⟩ := project_surjective g
  rw [project_smul] at hg
  constructor
  · intro hs
    obtain ⟨p,hp⟩ := soluble_iff_valid.mp hs
    have hq := (valid.change_iff (algebraMap F E)).mpr hp
    rw [← hg] at hq
    obtain ⟨P,hP⟩ := decode_exists hd (valid.pull_by hq)
    refine ⟨P,fun σ => ?_⟩
    apply (fixed_iff σ.toAlgHom.toRingHom (hρ σ P) (ht σ) (h σ) hP).mp
    rw [change_fixed]
  rintro ⟨P,hP⟩
  let p := pull (f⁻¹.val 0) (encode P)
  have hp : valid ((algebraMap F E).mapMatrix B) p := by
    apply valid.pull_by (g := f⁻¹)
    rw [← hg,inv_smul_smul]
    exact encode_valid P
  have he : equiv (pull (f.val 0) p) (encode P) := by
    unfold p
    rw [← pull_mul,G'.val_inv,Pi.inv_apply,Matrix.nonsing_inv_mul _ (f.isUnit_det 0),pull_one]
  apply descends hp
  intro σ
  exact (fixed_iff σ.toAlgHom.toRingHom (hρ σ P) (ht σ) (h σ) he).mpr (hP σ)

end TwoMarked.Orbit.Cover

#print axioms TwoMarked.Orbit.Cover.soluble_iff
