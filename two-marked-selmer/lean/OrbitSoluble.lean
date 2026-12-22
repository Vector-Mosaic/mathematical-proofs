import OrbitCoverClass
import DescentTransport

/-! Specialization to the actual local coefficient groups of the Selmer count. -/
open scoped Classical
noncomputable section
namespace TwoMarked.Selmer.Descent
open Orbit.Cover

theorem soluble_iff_transport (F : Type) [Field F] [CharZero F] {x : Label}
    (hd : (model x).Δ ≠ 0) {B : Orbit.Mat F} {g : Orbit.G (AlgebraicClosure F)}
    (hg : g • unitTensor (AlgebraicClosure F) x = (algebraMap F (AlgebraicClosure F)).mapMatrix B)
    (t : LocalGroup F → Points x (AlgebraicClosure F))
    (ht : ∀ τ, t τ + t τ = 0) (h : ∀ τ, Orbit.γ F τ g = g * translate (t τ) (ht τ)) :
    TwoMarked.LocalLift.Soluble B ↔ ∃ Q, ∀ τ, t τ = localAct F x τ Q - Q := by
  let E := AlgebraicClosure F
  let ρ := fun σ : LocalGroup F => move x σ.toRingEquiv.toRingHom
  have hρ (σ : LocalGroup F) (P : (equation x E).toAffine.Point) :
      change σ.toAlgHom.toRingHom (encode P) = encode (ρ σ P) := by
    exact change_encode σ.toRingEquiv.toRingHom (map_intCast _ _) (map_intCast _ _)
      (ρ σ) (move_some _) P
  let t' := fun σ => coords x E (t σ)
  have ht' (σ : LocalGroup F) : t' σ + t' σ = 0 := by
    dsimp only [t']
    rw [← map_add,ht,map_zero]
  rw [Orbit.Cover.soluble_iff (delta E hd) hg ρ hρ t' ht' h]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨Q,rfl⟩ := (coords x E).surjective P
    refine ⟨Q,fun τ => (coords x E).injective ?_⟩
    rw [map_sub,← coords_localAct]
    exact hP τ
  · rintro ⟨Q,hQ⟩
    refine ⟨coords x E Q,fun τ => ?_⟩
    unfold t' ρ
    rw [hQ,map_sub,coords_localAct]

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.soluble_iff_transport
