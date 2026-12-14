import ECBase

/-!
# A generator for the image of a rank-two endomorphism

A basis transfers the cyclic image calculation over `ZMod n` to the module.
The determinant at the identity shift detects whether the trace is a unit.
-/

namespace PrimeTwists.Elliptic
open Matrix

theorem rank_two_line {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module (ZMod n) M]
    (b : Module.Basis (Fin 2) (ZMod n) M) (f : Module.End (ZMod n) M)
    (h0 : LinearMap.det f = 0) (h1 : IsUnit (LinearMap.det (f - 1) - 1))
    (line : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod n), IsUnit A.trace → A.det = 0 →
      ∃ x : Fin 2 → ZMod n, addOrderOf (A *ᵥ x) = n ∧ ∀ y, ∃ k : ℤ, A *ᵥ y = k • (A *ᵥ x)) :
    ∃ T : M, addOrderOf (f T) = n ∧ ∀ U, ∃ k : ℤ, f U = k • (f T) := by
  let A := LinearMap.toMatrix b b f
  have hd : A.det = 0 := (LinearMap.det_toMatrix b f).trans h0
  have hs : LinearMap.det (f - 1) = (A - 1).det := by
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one]
  have ht : A.trace = 1 - LinearMap.det (f - 1) := by
    rw [hs, trace_fin_two, det_fin_two]
    rw [det_fin_two] at hd
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination hd
  have hu : IsUnit A.trace := by
    rw [ht, ← neg_sub]
    exact h1.neg
  obtain ⟨x, hx, hy⟩ := line A hu hd
  obtain ⟨T, rfl⟩ := b.equivFun.surjective x
  have hcoord (U : M) : A *ᵥ b.equivFun U = b.equivFun (f U) :=
    LinearMap.toMatrix_mulVec_repr b b f U
  rw [hcoord] at hx
  refine ⟨T, ?_, fun U => ?_⟩
  · exact (addOrderOf_injective b.equivFun.toAddEquiv.toAddMonoidHom b.equivFun.injective
      (f T)).symm.trans hx
  · obtain ⟨k, hk⟩ := hy (b.equivFun U)
    refine ⟨k, b.equivFun.injective ?_⟩
    rwa [map_zsmul, ← hcoord, ← hcoord]

end PrimeTwists.Elliptic

#print axioms PrimeTwists.Elliptic.rank_two_line
