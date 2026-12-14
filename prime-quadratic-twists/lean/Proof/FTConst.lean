import FTDiff
import FTLocal

/-!
# Rigidity on the upper half-plane

Choose a nonzero coordinate of a local representative. If the translated
differential vanishes everywhere, each coordinate in this chart has zero
derivative throughout a small open ball. Thus the points agree locally
even at the origin, and connectedness gives global constancy.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Filter UpperHalfPlane
open scoped Classical WeierstrassCurve Topology UpperHalfPlane Manifold

variable {W : WeierstrassCurve ℂ} {f : ℍ → W.toAffine.Point}

private theorem const_near (hf : Hol f) (hd : ∀ i τ, diff i f τ = 0) (τ : ℍ) :
    ∀ᶠ σ in 𝓝 τ, f σ = f τ := by
  let g := f ∘ ofComplex
  obtain ⟨k, hk⟩ : ∃ k, raw (g τ) k ≠ 0 := by
    by_cases h : g τ = 0
    · exact ⟨1, by simp [raw, h]⟩
    · exact ⟨2, by simp [raw, h]⟩
  have ha : ∀ᶠ z : ℂ in 𝓝 (τ : ℂ), 0 < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds τ.im_pos)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (ha.and ((hf τ).normalized hk).2)
  have hc (i : Fin 3) {z : ℂ} (hz : z ∈ Metric.ball (τ : ℂ) r) :
      normPoint k (g z) i = normPoint k (g τ) i := by
    apply Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (f := fun z => normPoint k (g z) i) (convex_ball _ _).isPreconnected
      _ _ hz (Metric.mem_ball_self hr)
    · intro x hx
      obtain ⟨hx',hxk⟩ := hb hx
      have h := ((hf ⟨x,hx'⟩).normalized hxk).1
      exact (hasDerivAt_pi.mp h.differentiableAt.hasDerivAt i).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨hx',hxk⟩ := hb hx
      exact dlog_zero_normal (hf ⟨x,hx'⟩) (fun j => hd j ⟨x,hx'⟩) hxk i
  filter_upwards [continuous_coe.continuousAt (x := τ) (Metric.ball_mem_nhds _ hr)] with σ hσ
  have he : normPoint k (g σ) = normPoint k (g τ) := funext fun i => hc i hσ
  have hrσ := norm_rep _ (hb hσ).2
  rw [he] at hrσ
  simpa [g] using hrσ.unique (norm_rep _ hk)

theorem Hol.constant (hf : Hol f) (hd : ∀ i τ, diff i f τ = 0) :
    ∃ R, ∀ τ, f τ = R := by
  have hl : IsLocallyConstant f := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro τ hτ
    filter_upwards [const_near hf hd τ] with σ hσ
    exact Set.mem_preimage.mpr (hσ.symm ▸ Set.mem_preimage.mp hτ)
  exact ⟨f default, fun τ => hl.apply_eq_of_preconnectedSpace τ _⟩

/-- Each component of the translated derivative is holomorphic on ℍ. -/
theorem Hol.mdifferentiable_diff (hf : Hol f) (i : Fin 3) : MDiff (diff i f) := by
  intro τ
  exact ((hf τ).analytic_dlog i).differentiableAt.mdifferentiableAt.comp τ (mdifferentiable_coe τ)

#print axioms Hol.constant
#print axioms Hol.mdifferentiable_diff

end PrimeTwists.ModularMap
