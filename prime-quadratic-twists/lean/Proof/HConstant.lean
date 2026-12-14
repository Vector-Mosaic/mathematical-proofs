import HGroup
import HTau
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Rigidity from algebraic abscissae

The finite fibres of the x-coordinate give a countable set of possible
points. Passing to projective points preserves continuity at the origin.
A preconnected subset of this countable set must be a singleton.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic Elliptic.Specialize WeierstrassCurve Filter
open scoped Classical UpperHalfPlane WeierstrassCurve Topology

variable {W : WeierstrassCurve ℂ}

private theorem countable_fibre (W : WeierstrassCurve ℂ) (x : ℂ) :
    {P : W.toAffine.Point | P.xCoord = x}.Countable := by
  by_cases he : ∃ Q : W.toAffine.Point, Q ≠ 0 ∧ Q.xCoord = x
  · obtain ⟨Q,hQ,hx⟩ := he
    refine (show ({0,Q,-Q} : Set W.toAffine.Point).Countable by simp).mono ?_
    intro P hP
    by_cases h : P = 0
    · simp [h]
    exact Set.mem_insert_of_mem _ (Affine.Point.eq_or_eq_neg_of_xCoord_eq h hQ
      ((show P.xCoord = x from hP).trans hx.symm))
  · refine (Set.countable_singleton (0 : W.toAffine.Point)).mono ?_
    exact fun P hP => by_contra fun h => he ⟨P,h,hP⟩

private theorem countable_algebraic (W : WeierstrassCurve ℂ) :
    {P : W.toAffine.Point | IsAlgebraic ℚ P.xCoord}.Countable := by
  have h := (Algebraic.countable ℚ ℂ).biUnion
    (t := fun x _ => {P : W.toAffine.Point | P.xCoord = x}) fun x _ => countable_fibre W x
  refine h.mono fun P hP => ?_
  exact Set.mem_iUnion.mpr ⟨P.xCoord, Set.mem_iUnion.mpr ⟨hP, rfl⟩⟩

/-- Continuous local representatives define a continuous map into projective points. -/
theorem Lifted.continuous_projective {A : Type} [TopologicalSpace A]
    {f : A → W.toAffine.Point} (hf : Lifted f) :
    Continuous (fun x => (f x).toProjective) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨r,hr,he⟩ := hf x
  apply Projective.Point.continuousAt_of_eventually_eq_mk hr
  filter_upwards [he] with y hy
  have hy' := Represents.iff_class.mp hy
  have hs := (f y).toProjective.nonsingular
  rw [hy'] at hs
  exact ⟨(Projective.nonsingularLift_iff _).mp hs, Projective.Point.ext hy'.symm⟩

/-- Algebraic abscissae everywhere force constancy on a preconnected domain. -/
theorem Lifted.constant {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → W.toAffine.Point} (hf : Lifted f)
    (ha : ∀ x, IsAlgebraic ℚ (f x).xCoord) (x y : A) : f x = f y := by
  have : CompletelyRegularSpace W.toProjective.Point :=
    .of_exists_uniformSpace ⟨IsTopologicalAddGroup.rightUniformSpace _, rfl⟩
  have : T35Space W.toProjective.Point := ⟨⟩
  have hr : (Set.range fun x => (f x).toProjective).Countable := by
    apply ((countable_algebraic W).image Affine.Point.toProjective).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,ha x,rfl⟩
  have hs := hr.isTotallyDisconnected _ (Set.Subset.refl _) (isPreconnected_range hf.continuous_projective)
  exact (Projective.Point.toAffineAddEquiv W.toProjective).symm.injective
    (hs ⟨x,rfl⟩ ⟨y,rfl⟩)

theorem continuous_up (p : ℕ) [Fact p.Prime] : Continuous (up p) := by
  rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff]
  exact continuous_const.mul UpperHalfPlane.continuous_coe

theorem continuous_down (p : ℕ) [Fact p.Prime] (i : Fin p) : Continuous (down p i) := by
  rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff]
  exact (UpperHalfPlane.continuous_coe.add continuous_const).div_const _

variable {B : ShortCurve} {n : ℕ}

/-- The maps through all p+1 superlattices lift locally, hence so does
the difference between their sum and a multiple of the original map. -/
theorem lifted_along_of_lifted (P : Parameter B n) (hP : Lifted (atTau P))
    (p : ℕ) [Fact p.Prime] (a : ℤ) : Lifted (along P p a) := by
  have h := Lifted.sum (u := fun (i : Fin p) τ => atTau P (down p i τ))
    fun i => hP.comp (continuous_down p i)
  exact ((hP.comp (continuous_up p)).add h).sub (hP.zsmul a)

/-- If every value of the Hecke difference has algebraic x-coordinate,
its value is independent of the upper half-plane parameter. -/
theorem along_constant (P : Parameter B n) (hn : n ≠ 0) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (h : ∀ τ, IsAlgebraic ℚ (along P p a τ).xCoord) (τ σ : ℍ) :
    along P p a τ = along P p a σ :=
  (lifted_along_of_lifted P (lifted_atTau P hn) p a).constant h τ σ

#print axioms along_constant
#print axioms lifted_along_of_lifted
#print axioms Lifted.constant
#print axioms continuous_up
#print axioms continuous_down
end PrimeTwists.Hecke
