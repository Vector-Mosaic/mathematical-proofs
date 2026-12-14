import PrimeTwists.OrderLatticeBasic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Realizing an integral norm as the grading of an even lattice

The submodule is the integer span of a real basis. The inner product is
defined by its Gram matrix, avoiding coordinates involving square roots.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Module Matrix ZLattice LatticeTheta
open scoped Classical RealInnerProductSpace
abbrev Three := Fin 3

structure Metric (U : Type) [AddCommGroup U] (d : U → ℤ) where
  V : Type
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  N : Submodule ℤ V
  [discrete : DiscreteTopology N]
  [full : IsZLattice ℝ N]
  even : IsEven N
  equiv : N ≃ₗ[ℤ] U
  deg : ∀ x : N, d (equiv x) = (shellIndex x : ℤ)

attribute [instance] Metric.norm Metric.inner Metric.fd Metric.discrete Metric.full

variable {U : Type} [AddCommGroup U] (b : Basis Three ℤ U) (d : U → ℤ)
    (g : LinearMap.BilinForm ℤ U)

theorem gram_pos (hd : ∀ u, g u u = 2 * d u) (hp : ∀ u, u ≠ 0 → 0 < d u)
    (v : Three → ℤ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (LinearMap.BilinForm.toMatrix b g) *ᵥ v := by
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hd]
  exact mul_pos two_pos (hp _ (fun h => hv (b.equivFun.symm.injective (h.trans (map_zero _).symm))))

theorem gram_symm (hs : ∀ u v, g u v = g v u) :
    (LinearMap.BilinForm.toMatrix b g).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.toMatrix_apply, hs]

private theorem cast_gram (A : Matrix Three Three ℤ) (x : Three → ℤ) :
    (↑(x ⬝ᵥ A *ᵥ x) : ℝ) =
      (fun i => (x i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ)) := by
  simp [dotProduct, Matrix.mulVec]

def latticeOfBasis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : Basis Three ℝ V)
    (hd : ∀ u, g u u = 2*d u)
    (hm : ∀ v, ‖v‖ ^ 2 = e.equivFun v ⬝ᵥ
      (LinearMap.BilinForm.toMatrix b g).map (Int.cast : ℤ → ℝ) *ᵥ e.equivFun v) :
    Metric U d := by
  let N := Submodule.span ℤ (Set.range e)
  let u := (e.restrictScalars ℤ).equivFun.trans b.equivFun.symm
  have hlen (x : N) : ‖(x : V)‖ ^ 2 = 2 * (d (u x) : ℝ) := by
    let y := (e.restrictScalars ℤ).equivFun x
    have he : e.equivFun x.val = fun i => (y i : ℝ) := by
      ext i
      exact (e.restrictScalars_repr_apply ℤ x i).symm
    rw [hm, he, ← cast_gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hd,
      Int.cast_mul, Int.cast_ofNat]
    rfl
  have hN : IsEven N := isEven_iff.mpr fun v hv => ⟨d (u ⟨v,hv⟩), hlen ⟨v,hv⟩⟩
  letI : DiscreteTopology N := hN.discreteTopology
  letI : IsZLattice ℝ N := ⟨ZSpan.span_top e⟩
  refine { V := V, N := N, even := hN, equiv := u, deg := ?_ }
  intro x
  have hx := norm_sq_shellIndex hN x
  rw [hlen] at hx
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hx)

def latticeOfGram (hd : ∀ u, g u u = 2*d u)
    (hg : ((LinearMap.BilinForm.toMatrix b g).map (Int.cast : ℤ → ℝ)).PosDef) :
    Metric U d := by
  let A := (LinearMap.BilinForm.toMatrix b g).map (Int.cast : ℤ → ℝ)
  refine @latticeOfBasis U _ b d g (Three → ℝ)
    (A.toNormedAddCommGroup hg) (A.toInnerProductSpace hg.posSemidef)
    (inferInstanceAs (FiniteDimensional ℝ (Three → ℝ))) (Pi.basisFun ℝ Three) hd ?_
  intro v
  refine Eq.trans (@real_inner_self_eq_norm_sq _ (A.toSeminormedAddCommGroup hg.posSemidef)
    (A.toInnerProductSpace hg.posSemidef) v).symm ?_
  change A *ᵥ v ⬝ᵥ star v = v ⬝ᵥ A *ᵥ v
  rw [star_trivial, dotProduct_comm]

#print axioms gram_pos
#print axioms latticeOfGram
end PrimeTwists.Canonical
