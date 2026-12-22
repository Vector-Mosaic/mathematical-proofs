import Selmer
import GlueGalois

/-!
# Semilinear descent over an algebraic closure

Trace a vector over a finite orbit, weighting by a scalar in the fixed
field of an open stabilizer. Independence of embeddings makes it possible
to keep any prescribed nonzero linear functional nonzero.
-/

noncomputable section
open Filter Topology TwoMarked.Selmer
open scoped Classical
namespace TwoMarked.Obstruction

theorem fixed_value {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
    {x : L} (h : ∀ σ : L ≃ₐ[F] L, σ x = x) :
    ∃ t : F, algebraMap F L t = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h

theorem orbit_lc (t : K) : IsLocallyConstant (fun σ : G => σ t) :=
  Orbit.coord_locallyConstant ℚ t

section Descent
variable {V : Type} [AddCommGroup V] [Module K V]

structure SemiAction (V : Type) [AddCommGroup V] [Module K V] where
  act : G → V →+ V
  one : ∀ v, act 1 v = v
  mul : ∀ σ τ v, act (σ*τ) v = act σ (act τ v)
  semilinear : ∀ σ t v, act σ (t • v) = (σ t) • (act σ v)
  locally : ∀ v, ∀ᶠ σ in 𝓝 1, act σ v = v

theorem SemiAction.fixed (A : SemiAction V) (f : V →ₗ[K] K) (v : V) (h : f v ≠ 0) :
    ∃ w : V, (∀ σ, A.act σ w = w) ∧ f w ≠ 0 := by
  obtain ⟨L,hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
    {σ : G | A.act σ v = v}).1 (A.locally v)
  let r : G →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  have surj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective K
  choose lift hlift using surj
  have heq {σ τ : G} (hs : r σ = r τ) : A.act σ v = A.act τ v := by
    have he : r (τ⁻¹*σ) = 1 := by rw [map_mul,map_inv,hs,inv_mul_cancel]
    have hi : τ⁻¹*σ ∈ L.fixingSubgroup := by
      exact (L.mem_fixingSubgroup_iff _).2 he
    have hv : A.act (τ⁻¹ * σ) v = v := hL hi
    have e := congrArg (A.act τ) hv
    rwa [← A.mul,mul_inv_cancel_left] at e
  let w (z : L) : V := ∑ γ : L ≃ₐ[ℚ] L, (γ z : K) • A.act (lift γ) v
  have hw (z : L) (σ : G) : A.act σ (w z) = w z := by
    unfold w
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (r σ)) _ _ (fun γ => ?_)
    rw [A.semilinear,← A.mul]
    have hr : A.act (σ*lift γ) v = A.act (lift (r σ*γ)) v := by
      apply heq
      rw [map_mul,hlift,hlift]
    rw [hr]
    have hrz : (↑((r σ) (γ z)) : K) = σ (γ z : K) :=
      AlgEquiv.restrictNormalHom_apply L.1 _ _
    rw [← hrz]; rfl
  by_contra! none
  let χ (γ : L ≃ₐ[ℚ] L) : L →* K := L.val.toMonoidHom.comp γ.toMonoidHom
  have hi : Function.Injective χ := by
    intro γ δ he
    ext z
    exact DFunLike.congr_fun he z
  have lin := (linearIndependent_monoidHom L K).comp χ hi
  have hsum : ∑ γ, (f (A.act (lift γ) v)) • (χ γ : L → K) = 0 := by
    ext z
    have h' := none (w z) (hw z)
    unfold w at h'
    simp only [map_sum,map_smul,smul_eq_mul] at h'
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    convert h' using 1
    apply Finset.sum_congr rfl
    intro γ _
    exact mul_comm _ _
  have hz := Fintype.linearIndependent_iff.mp lin (fun γ => f (A.act (lift γ) v)) hsum 1
  have he : A.act (lift 1) v = A.act 1 v := heq (by rw [hlift,map_one])
  rw [he,A.one] at hz
  exact h hz

end Descent

end TwoMarked.Obstruction
