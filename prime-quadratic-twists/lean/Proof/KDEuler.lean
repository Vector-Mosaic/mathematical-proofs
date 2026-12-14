import KDPoly
import KDInr

/-!
# A first layer of points

The same open subgroup works for all sufficiently large auxiliary primes.
No Selmer conditions or global rank conditions enter this definition.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

def Rotation (H : Subgroup GQ) [H.Normal] (χ : GQ →* ℤˣ)
    (p : ℕ) [Fact p.Prime] (δ : H →* Multiplicative (ZMod (p+1))) : Prop :=
  IsLocallyConstant δ ∧
  (∀ t : GQ, ∀ h : H, (δ ⟨t⁻¹ * h * t, (inferInstance : H.Normal).conj_mem' _ h.property _⟩).toAdd = (χ t : ℤ) • (δ h).toAdd) ∧
  (∀ r : ℕ, ∀ [Fact r.Prime], r ≠ p → ∀ h : H, Inr r h → δ h = 1) ∧
  (∀ h : H, ∀ a : ZMod p, ¬ IsSquare a →
    (∀ z : Tate.K, z ^ p = 1 → (h : GQ) z = z ^ a.val) → Odd (δ h).toAdd.val)

def Layer (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ)
    (H : Subgroup GQ) [H.Normal] (p : ℕ) [Fact p.Prime] (s : Fibre E p) : Prop :=
  ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H χ p δ ∧
  ∃ α : ZMod (p+1) → Tate.Points E.model,
    (∀ (h : H) i, Tate.act E.model h (α i) = α ((δ h).toAdd + i)) ∧
    (∑ i, α i) = fibreTrace s • Y ∧
    ∀ (g : GQ) i, s.red (Tate.act E.model g (α i)) = (χ g : ℤ) • s.F (s.red Y)

def FirstLayers (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∃ s : Fibre E p,
      (∀ g : GQ, Inr p g → ∀ P, s.red (Tate.act E.model g P) = s.red P) ∧
      Layer E Y χ H p s

end PrimeTwists.Descent
