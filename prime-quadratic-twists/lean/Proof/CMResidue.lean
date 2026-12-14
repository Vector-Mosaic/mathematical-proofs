import ClassPacket
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The CM tangent root at the selected valuation

Every algebraic integer maps to the valuation ring under the chosen
embedding. Its residue gives the tangent character. The two tangent
roots are distinct when the discriminant is a nonsquare at the odd prime.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    (F : Domain) (ι : F.K →ₐ[ℚ] Tate.K)

/-- The algebraic integers in the chosen embedding land in the valuation ring. -/
def liftIntegers : 𝓞 F.K →+* s.v.valuationSubring := by
  refine (ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)).codRestrict s.v.valuationSubring ?_
  intro x
  have hx : IsIntegral ℤ (ι (algebraMap (𝓞 F.K) F.K x)) :=
    (NumberField.RingOfIntegers.isIntegral_coe x).map ι
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hx.tower_top (A := s.v.valuationSubring))
  change ι (algebraMap (𝓞 F.K) F.K x) ∈ s.v.valuationSubring
  rw [← hy]
  exact y.property

theorem liftIntegers_coe (x : 𝓞 F.K) :
    (liftIntegers s F ι x : Tate.K) = ι (x : F.K) := rfl

/-- Reduction through the same place used for the class points. -/
def residue : 𝓞 F.K →+* s.field :=
  (IsLocalRing.residue s.v.valuationSubring).comp (liftIntegers s F ι)

theorem residue_apply (x : 𝓞 F.K) :
    residue s F ι x = IsLocalRing.residue s.v.valuationSubring (liftIntegers s F ι x) := rfl

/-- The integral generator in the fixed CM presentation. -/
def Domain.theta (F : Domain) : 𝓞 F.K := F.order.symm QuadraticAlgebra.omega

theorem theta_ext {R : Type} [Ring R] (f g : 𝓞 F.K →+* R)
    (h : f F.theta = g F.theta) : f = g := by
  have he : f.toIntAlgHom.comp F.order.symm.toAlgHom =
      g.toIntAlgHom.comp F.order.symm.toAlgHom := QuadraticAlgebra.algHom_ext h
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := F.order.symm.surjective x
  exact DFunLike.congr_fun he z

theorem Domain.theta_relation (F : Domain) :
    (2 * F.theta - 1) ^ 2 = ((1 - 4 * F.c : ℤ) : 𝓞 F.K) :=
  (Orientations.trace_zero_relation F.c _).mpr
    (QuadraticAlgebra.lift.symm F.order.symm.toAlgHom).property

/-- The residue of the discriminant square root in the chosen orientation. -/
def root : s.field := residue s F ι (2 * F.theta - 1)

theorem root_sq :
    (root s F ι) ^ 2 = algebraMap (ZMod p) s.field ((1 - 4 * F.c : ℤ) : ZMod p) := by
  rw [root, ← map_pow, F.theta_relation, map_intCast, map_intCast]

theorem root_distinct (h : legendreSym p (1 - 4 * F.c) = -1) :
    root s F ι ≠ -(root s F ι) := by
  intro he
  have hz : root s F ι = 0 := by
    apply (mul_eq_zero.mp (show 2 * root s F ι = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left s.two_ne
  have ha := (root_sq s F ι).symm
  rw [hz, zero_pow (by decide)] at ha
  have hd := (legendreSym.eq_zero_iff p (1 - 4 * F.c)).mpr
    ((map_eq_zero_iff _ (algebraMap (ZMod p) s.field).injective).mp ha)
  rw [h] at hd
  exact neg_ne_zero.mpr one_ne_zero hd

#print axioms liftIntegers_coe
#print axioms residue_apply
#print axioms theta_ext
#print axioms root_sq
#print axioms root_distinct
end PrimeTwists.Canonical
