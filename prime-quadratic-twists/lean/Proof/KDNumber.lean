import KDRows
import KDDet
import KDWheelGal
import ECPeriodFamily

/-! A common numbering of the cyclic kernels on the CM curves. -/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize
open scoped Classical NumberField WeierstrassCurve

abbrev Lines (W : WeierstrassCurve Tate.K) (p : ℕ) :=
  KDSubgroup p (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ))

def Numbered (W : WeierstrassCurve Tate.K) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    {H : Subgroup GQ} (δ : H →* Multiplicative (ZMod (p+1))) : Prop :=
  ∃ w : ZMod (p+1) ≃ Lines W p, ∀ (u : H) (hu : W.map u.val.toRingHom = W) i,
    Wheel.move (galTorsion hu p) (w i) = w ((δ u).toAdd + i)

end PrimeTwists.Descent
