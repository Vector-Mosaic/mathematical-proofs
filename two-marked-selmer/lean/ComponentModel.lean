import ComponentShort
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
import TauCeti.NumberTheory.LocalField.Padic

/-! The original short equation at p, and the number of classes used in the gap estimate. -/

open WeierstrassCurve ValuativeRel
open scoped Classical

noncomputable section

namespace TwoMarked.Component

variable (p : ℕ) [Fact p.Prime] (A B : ℤ)

/-- Use the specified equation, without first replacing it by a minimal one. -/
def model : WeierstrassCurve ℚ_[p] :=
  (short (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])

theorem model_eq : model p A B = short (A : ℚ_[p]) (B : ℚ_[p]) := by
  simp [model, short, WeierstrassCurve.map]

theorem model_baseChange :
    (short (A : (valuation ℚ_[p]).valuationSubring) (B : (valuation ℚ_[p]).valuationSubring)).baseChange
        ℚ_[p] = model p A B := by
  simp [model_eq, short, WeierstrassCurve.baseChange, WeierstrassCurve.map]

instance model_integral : WeierstrassCurve.IsIntegral (valuation ℚ_[p]).valuationSubring
    (model p A B) :=
  ⟨_, (model_baseChange p A B).symm⟩

theorem model_Δ : (model p A B).Δ = ((short A B).Δ : ℚ_[p]) := by
  rw [model_eq]
  exact (show short (A : ℚ_[p]) (B : ℚ_[p]) = (short A B).map (Int.castRingHom ℚ_[p]) by
    simp [short, WeierstrassCurve.map]) ▸ ((short A B).map_Δ (Int.castRingHom ℚ_[p]))

theorem model_elliptic (hd : (short A B).Δ ≠ 0) : (model p A B).IsElliptic := by
  rw [isElliptic_iff, model_Δ, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr hd

/-- Points whose reduction on the specified equation is nonsingular. -/
def smooth : AddSubgroup (model p A B).toAffine.Point :=
  Affine.nonsingularReduction (valuation ℚ_[p]) (model p A B).toAffine

/-- A budget of one class at good primes. At 2 and 3 a further factor at most
`10` accounts for one possible change of scale to reach a minimal equation. -/
def colors : ℕ :=
  if p ∣ (short A B).Δ.natAbs then
    (if p ≤ 3 then 10 else 1) * max 4 (padicValNat p (short A B).Δ.natAbs)
  else 1

end TwoMarked.Component
