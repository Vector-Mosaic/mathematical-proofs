import ECLevel
import ECFactor
import ECFrame
import ECMultiplier
import ECTransport
import CMClassification

/-!
# Supersingular pairs in the geometric residue field

A choice of a generator T names a cyclic subgroup. Only that subgroup
enters its endomorphism ring. We use noncommutativity of the geometric
endomorphisms to specify supersingularity.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Matrix Orientations
open scoped Classical WeierstrassCurve

structure Pair (F : Type) [Field F] (n : ℕ) where
  W : WeierstrassCurve F
  [ell : W.IsElliptic]
  T : W.toAffine.Point
  ht : addOrderOf T = n
  ss : ∃ x y : Endo W, x*y ≠ y*x

attribute [instance] Pair.ell

namespace Pair
variable {F : Type} [Field F] {n r : ℕ} (A : Pair F n)

abbrev R := ↥(level A.T)
def differential : A.R →+* F := (tangent A.W).comp (level A.T).subtype
def onLevel : A.R →+* ZMod n := scalar A.T A.ht

theorem subgroup (f : A.R) (a : ℤ) :
    A.onLevel f = (a : ZMod n) ↔ f.val.pointMap A.T = a • A.T :=
  scalar_eq_iff A.T A.ht f a

theorem coefficient (f : A.R) :
    f.val.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential A.W.toAffine) =
      A.differential f • WeierstrassCurve.Affine.invariantDifferential A.W.toAffine :=
  tangent_spec A.W _

theorem positive (f : A.R) (hf : f ≠ 0) : 0 < (f.val.degree : ℤ) := by
  have h : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  exact_mod_cast Nat.pos_of_ne_zero ((Isogeny.Hom.degree_eq_zero_iff _).not.mpr h)

variable [Fact r.Prime] {e : Frame A.W r} [IsAlgClosed F]

theorem divide (hr : (r : F) ≠ 0) (hc : r.Coprime n) (M : Matrices A.W e)
    (f : A.R) (h : PadicInt.toZMod.mapMatrix (M.rep f.val) = 0) :
    ∃ g : A.R, f = r • g := by
  have ht : f.val.torsionLinearMap r = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [← M.first, h, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := factor hr f.val ht
  exact saturated A.T A.ht hc f y hy

end Pair

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime]

/-- Finite list of representatives with the reduced modular image of
each pair. All curves and all cyclic subgroups are over the same field. -/
structure FibreList (n : ℕ) (s : Fibre B p) where
  I : Type
  [fin : Fintype I]
  pair : I → Pair s.field n
  image : I → s.small

attribute [instance] FibreList.fin

#print axioms Pair.subgroup
#print axioms Pair.coefficient
#print axioms Pair.divide
end PrimeTwists.Elliptic
