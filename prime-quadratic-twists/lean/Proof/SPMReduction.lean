import SPMTate
import SPT

/-!
# A common coefficient on the full torsion tower

The Galois element giving a scalar is fixed before choosing the finite
level. Both finite coefficients are ordinary nonnegative integers, and
the scalar difference identity is taken in the residue ring.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Matrix
open scoped Classical WeierstrassCurve

variable (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Use the existing two-adic homothety argument in the new coordinates. -/
theorem tate_scalar_two :
    ∃ σ : GQ, ∃ u : ℤ_[2], u ≠ 1 ∧ ρ E 2 σ = u • 1 := by
  obtain ⟨g, hg⟩ := det_nontorsion E 2
  exact scalar_two (ρ E 2) (continuous_ρ E 2) (mixing E 2) cc
    (Tate.conjugation_squared Tate.embedding) (det_cc E 2) g hg

theorem trace_cc_ne_two :
    ∃ h : GQ, (ρ E ℓ cc * ρ E ℓ h * ρ E ℓ cc * ρ E ℓ h⁻¹).trace ≠ 2 :=
  (mixing E ℓ).trace_ne_two cc (Tate.conjugation_squared Tate.embedding) (det_cc E ℓ)

/-- Remove the unit part of the scalar difference and reduce the action.
The same σ and C work over every finite quotient. -/
theorem reduce_scalar {σ : GQ} {a : ℤ_[ℓ]} (ha : a ≠ 1) (he : ρ E ℓ σ = a • 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, ∃ u c : ℕ,
      (∀ X : Tate.Points E.model, (ℓ^j : ℕ) • X = 0 → Tate.act E.model σ X = u • X) ∧
      (c : ZMod (ℓ^j)) * ((u : ZMod (ℓ^j)) - 1) = (C : ZMod (ℓ^j)) := by
  obtain ⟨C, hC, hc⟩ := scalar_difference ha
  refine ⟨C, hC, ?_⟩
  intro j
  obtain ⟨c, hd⟩ := hc j
  exact ⟨(PadicInt.toZModPow j a).val, c, tors_of_scalar E ℓ j σ a he, by
    rw [ZMod.natCast_zmod_val]
    exact hd⟩

#print axioms tate_scalar_two
#print axioms trace_cc_ne_two
#print axioms reduce_scalar

end PrimeTwists.ShaProof
