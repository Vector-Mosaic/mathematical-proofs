import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure

open TauCeti ValuativeRel

namespace PrimeTwists.Descent

/-- Inertia acting on a separable closure, as used in TauCeti's local Kummer condition. -/
noncomputable abbrev sepInertia (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Subgroup (AbsoluteGaloisGroup F) :=
  (inertiaSubgroup F).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom

end PrimeTwists.Descent
