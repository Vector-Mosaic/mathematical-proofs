import QuarticTensorSection
import QuarticTensorMap
import QuarticGapInvariant

/-!
# The common discriminant on regular tensors

A scalar extension places a regular tensor in the orbit of the distinguished
section. Its quartic discriminant is invariant under transport to that
section and commutes with scalar extension.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Matrix

variable {K : Type} [Field K] [CharZero K]

theorem disc_transform (g : G' K) (B : Mat K) (i : Fin 4) :
    disc (quarticOf B i) = disc (quarticOf (g • B) i) :=
  (transforms_quarticOf g.val B g.property i).disc_eq (g.isUnit_det i).ne_zero

theorem disc_smul (g : G K) (B : Mat K) (i : Fin 4) :
    disc (quarticOf B i) = disc (quarticOf (g • B) i) := by
  obtain ⟨g,rfl⟩ := project_surjective g
  exact disc_transform g B i

theorem disc_quarticOf_regular {B : Mat K} {a b r s : K}
    (h : label B = (a,b,r,s)) (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    (i : Fin 4) : disc (quarticOf B i) = 256 * (weier a b r s).Δ := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hd' : (weier (φ a) (φ b) (φ r) (φ s)).Δ ≠ 0 := by
    rw [← map_weier_delta]
    exact (map_ne_zero φ).mpr hd
  have hr' : φ r + 2*φ s ≠ 0 := by
    simpa only [map_add, map_mul, map_ofNat] using (map_ne_zero φ).mpr hr
  obtain ⟨g,hg⟩ := (smooth_fiber hd' hr').mp (map_label_of_eq φ h)
  apply φ.injective
  rw [map_disc, map_quarticOf, ← hg, ← disc_smul, disc_B0,
    map_mul, map_weier_delta, map_ofNat]

end TwoMarked.QuarticGap

