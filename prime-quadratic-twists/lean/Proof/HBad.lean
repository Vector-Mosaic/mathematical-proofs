import HUExist
import HULift
import HUParam
import HRelation
import HUniform
import HBoundary
import HAlgebraic

/-!
# Finitely many reductions over the cusps

A complex evaluation over the free ultrafilter gives one polynomial
for the whole affine family. Its specialization at inverse j equal to
zero controls the image of every bad input.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Filter Polynomial WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

theorem some_eval : Nonempty Eval := by
  have : ∃ t : ℂ, Transcendental ℚ t := by
    let : Uncountable ℂ := Complex.ofReal_injective.uncountable
    by_contra! h
    apply (Set.not_countable_univ (α := ℂ))
    exact (Algebraic.countable ℚ ℂ).mono fun z _ => (show IsAlgebraic ℚ z from of_not_not (h z))
  obtain ⟨t,ht⟩ := this
  obtain ⟨L,-⟩ := ultra_eval (fun i => (i : Tate.K)) Nat.cast_injective t ht
  exact ⟨L⟩

variable {B : ShortCurve} {n : ℕ}

private theorem cusp_polynomial (P : Parameter B n) (hn : n ≠ 0) :
    ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧
      ∀ (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = n → W.j ≠ 0 →
        F.eval₂ (aeval (P.overQbar W T).xCoord).toRingHom W.j⁻¹ = 0 := by
  obtain ⟨L⟩ := some_eval
  let X : Set (Tate.K × Tate.K) := {y | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
    (T : W.toAffine.Point), addOrderOf T = n ∧ W.j ≠ 0 ∧
    (P.overQbar W T).xCoord = y.1 ∧ W.j⁻¹ = y.2}
  suffices ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧
      ∀ x z, (x,z) ∈ X → F.eval₂ (aeval x).toRingHom z = 0 by
    obtain ⟨F,hF,h⟩ := this
    exact ⟨F,hF,fun W hW T ht hj => h _ _ ⟨W,hW,T,ht,hj,rfl,rfl⟩⟩
  apply uniform_relation L X
  intro x z h
  choose W hW T ht hj hx hz using h
  let V := L.curve W
  let : V.IsElliptic := L.curve_elliptic W
  obtain ⟨U,hU⟩ := L.rel_exists (V := V) (W := W) rfl T
  have hu := (hU.order hn).mpr (Eventually.of_forall ht)
  have ex : L.e x = (P.value V U).xCoord :=
    (congrArg L.e (funext hx).symm).trans (rel_value P hU ht hu).2.2.1
  have ez : L.e z = V.j⁻¹ := by
    rw [← show (fun i => (W i).j⁻¹) = z from funext hz, L.inv, ← L.curve_j W]
  have hv : V.j ≠ 0 := by
    rw [show V.j = _ from L.curve_j W]
    exact (L.ne_zero _).mpr (Eventually.of_forall hj)
  rw [ex,ez]
  exact relation (inv_ne_zero hv) (value_algebraic P hn V U hu)

theorem bad_finite (P : Parameter B n) (hn : n ≠ 0) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime] (s : Fibre B p),
      Set.Finite {Q : s.points | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
        (T : W.toAffine.Point), addOrderOf T = n ∧ 1 < s.v W.j ∧ s.red (P.overQbar W T) = Q} := by
  let X : Set (Tate.Points B.model × Tate.K) :=
    {y | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic) (T : W.toAffine.Point),
      addOrderOf T = n ∧ W.j ≠ 0 ∧ P.overQbar W T = y.1 ∧ W.j⁻¹ = y.2}
  obtain ⟨F,hF,h⟩ := cusp_polynomial P hn
  have he (Y z) (hY : (Y,z) ∈ X) : F.eval₂ (aeval Y.xCoord).toRingHom z = 0 := by
    obtain ⟨W,hW,T,ht,hj,e,d⟩ := hY
    rw [← show P.overQbar W T = Y from e, ← show W.j⁻¹ = z from d]
    exact h W T ht hj
  obtain ⟨N,hN⟩ := boundary_finite X F hF he
  refine ⟨N, fun p hp _ s => (hN p hp s).subset ?_⟩
  rintro Q ⟨W,hW,T,ht,hj,e⟩
  have hj' : W.j ≠ 0 := by
    intro h0
    simp [h0] at hj
  refine ⟨P.overQbar W T,W.j⁻¹,⟨W,hW,T,ht,hj',rfl,rfl⟩,?_,e⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hj

#print axioms bad_finite
end PrimeTwists.Hecke
