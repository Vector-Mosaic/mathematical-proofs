import ECSpecialization

/-!
# CM reduction before the choice of a cyclic subgroup

A CM action specifies no level. The predicate Line says how each
integer of the quadratic field acts on a single point. Its order is
given separately. Intertwining concerns the actions on the two curves.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

def Line (a : 𝓞 F.K →+* Endo W) (q : 𝓞 F.K →ₐ[ℤ] ZMod n)
    (T : W.toAffine.Point) : Prop :=
  ∀ z : 𝓞 F.K, ∀ k : ℤ, q z = (k : ZMod n) → (a z).pointMap T = k • T

def Intertwines (a : 𝓞 F.K →+* Endo W) (b : 𝓞 F.K →+* Endo V)
    (e : Isogeny W.toAffine V.toAffine) : Prop :=
  ∀ z : 𝓞 F.K, (b z).comp (Hom.ofIsogeny e) = (Hom.ofIsogeny e).comp (a z)

theorem Intertwines.maps {a : 𝓞 F.K →+* Endo W} {b : 𝓞 F.K →+* Endo V}
    {e : Isogeny W.toAffine V.toAffine} (h : Intertwines (F := F) a b e)
    {q : 𝓞 F.K →ₐ[ℤ] ZMod n} {T : W.toAffine.Point} (hT : Line (F := F) a q T) :
    Line (F := F) b q ((Hom.ofIsogeny e).pointMap T) := by
  intro z k hk
  rw [← Hom.comp_pointMap, h z, Hom.comp_pointMap, hT z k hk, Hom.pointMap_zsmul]

end PrimeTwists.Elliptic
