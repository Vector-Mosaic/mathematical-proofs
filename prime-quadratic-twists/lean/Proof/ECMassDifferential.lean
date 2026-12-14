import ECMassBase
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The degree pairing in the characteristic of the base field

On invariant differentials the polarization of degree is the sum of
the two cross products of the scalars for a morphism and its dual.
The Gram matrix therefore factors through a space of dimension two.
-/

namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny WeierstrassCurve.Affine

/-- The integral degree pairing has rank at most two modulo the characteristic. -/
theorem mod_p_rank {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic]
    (b : Module.Basis (Fin 4) ℤ (Maps W V)) :
    ((gram b).map (Int.castRingHom (ZMod p))).rank ≤ 2 := by
  choose x hx using fun i => (b i).existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  choose y hy using fun i => (b i).dual.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  have hpair (i j : Fin 4) : (polar (b i) (b j) : K) = y i * x j + x i * y j := by
    have h := Hom.dual_comp_add_dual_comp (b i) (b j)
    change _ = polar (b i) (b j) • Hom.id W.toAffine at h
    apply smul_left_injective K (invariantDifferential_ne_zero W.toAffine)
    dsimp only
    rw [Int.cast_smul_eq_zsmul, ← Hom.pullbackDifferential_zsmul_id_invariantDifferential,
      ← h, Hom.pullbackDifferential_add_invariantDifferential,
      Hom.pullbackDifferential_comp, Hom.pullbackDifferential_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hy i, hy j, map_smul, map_smul, hx j, hx i,
      ← mul_smul, ← mul_smul, ← add_smul, mul_comm (y j)]
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  rw [← Matrix.rank_map _ (algebraMap (ZMod p) K), Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of (fun i => ![y i, x i]), Matrix.of (fun k j => ![x j, y j] k), ?_⟩
  ext i j
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, hpair]

#print axioms mod_p_rank
end PrimeTwists.Elliptic.Mass
