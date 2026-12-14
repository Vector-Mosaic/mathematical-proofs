import ECParamSpecialization

/-!
# Using a single rational map
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

open Canonical

variable (P : Parameter B (conductor B))

/-- Extend by the identity point on other curves. This supplies the type
of an image system, without requiring any other parametrization. -/
def Parameter.system : Images := fun C =>
  if h : B = C then h ▸ P.images else fun _ _ _ => 0

theorem Parameter.system_eq : P.system B = P.images := by
  simp [system]

theorem Parameter.specialize : SpecializationAt B embeddings P.system :=
  specialization P (fun _ _ _ _ => by rw [P.system_eq])

#print axioms Parameter.specialize

end PrimeTwists.Elliptic.Specialize
