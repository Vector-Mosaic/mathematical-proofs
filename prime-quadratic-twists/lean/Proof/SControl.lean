import SControlCore
import SPMScalar
import SPTv

/-!
# Uniform bounds for the kernel of restriction

For a fixed prime, a single homothety controls all division levels,
including level zero. At sufficiently large primes one can remove all
loss, using the scalar −1 or averaging over an image of coprime order.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open scoped Classical WeierstrassCurve

theorem control_fixed (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, Control E (ℓ^j) C := by
  obtain ⟨C,hC,h⟩ := finite_scalar E ℓ
  refine ⟨C,hC,fun j => ?_⟩
  obtain ⟨σ,u,c,hu,hc⟩ := h j
  exact control_scalar σ u c hu hc

theorem control_large (E : ShortCurve) :
    ∃ N : ℕ, ∀ ℓ > N, ∀ [Fact ℓ.Prime], Control E ℓ 1 := by
  obtain ⟨N,h⟩ := image_dichotomy E
  refine ⟨max N 2, ?_⟩
  intro ℓ hℓ hp
  obtain ⟨hn,h₂⟩ := max_lt_iff.mp hℓ
  rcases h ℓ hn with ⟨σ,hσ⟩ | hc
  · exact control_neg h₂ σ hσ
  · exact (control_average E ℓ).of_coprime hc

#print axioms control_fixed
#print axioms control_large

end PrimeTwists.ShaProof
