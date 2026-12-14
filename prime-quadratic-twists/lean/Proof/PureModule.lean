import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The pure lattice in a rank-four order

The trace-zero elements congruent to scalars modulo two have the same
rank as the kernel of the trace. Indeed the lattice lies in that kernel
and contains its double. The trace image likewise lies between twice
the integers and all the integers.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Module

/-- The trace-zero part of the sum of the scalars and twice the order. -/
def pure (R : Type) [Ring R] (tr : R →+ ℤ) : Submodule ℤ R where
  carrier := {y | tr y = 0 ∧ ∃ (a : ℤ) (z : R), y = a • (1 : R) + (2 : ℕ) • z}
  zero_mem' := ⟨map_zero tr, 0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,a,u,hu⟩ ⟨hy,b,v,hv⟩
    refine ⟨by rw [map_add, hx, hy, add_zero], a + b, u + v, ?_⟩
    rw [hu, hv, add_smul, smul_add, add_add_add_comm]
  smul_mem' := by
    rintro c y ⟨hy,a,z,hz⟩
    refine ⟨by rw [map_zsmul, hy, smul_zero], c * a, c • z, ?_⟩
    rw [hz, smul_add, mul_smul, smul_comm c (2 : ℕ)]

variable {R : Type} [Ring R]

theorem pure_mem (tr : R →+ ℤ) (y : R) :
    y ∈ pure R tr ↔ tr y = 0 ∧ ∃ (a : ℤ) (z : R), y = a • (1 : R) + (2 : ℕ) • z := Iff.rfl

/-- Rank-nullity over the integers, with the finite-index conditions
accounted for by the two inclusions after doubling. -/
def pureBasis [CharZero R] (tr : R →+ ℤ) (h : tr 1 = 2)
    (b : Basis (Fin 4) ℤ R) : Basis (Fin 3) ℤ (pure R tr) := by
  have : Module.Finite ℤ R := Module.Finite.of_basis b
  have : Module.Free ℤ R := Module.Free.of_basis b
  let f := tr.toIntLinearMap
  have hR : finrank ℤ R = 4 := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hr : finrank ℤ (LinearMap.range f) = 1 := by
    apply le_antisymm
    · simpa using (LinearMap.range f).finrank_le
    · have hle := LinearMap.finrank_le_of_isSMulRegular (⊤ : Submodule ℤ ℤ)
        (LinearMap.range f) (smul_right_injective ℤ (two_ne_zero : (2 : ℤ) ≠ 0)) (by
          intro x _
          refine ⟨x • (1 : R), ?_⟩
          change tr _ = _
          rw [map_zsmul, h, smul_eq_mul, smul_eq_mul, mul_comm])
      simpa using hle
  have hk := f.rank_range_add_rank_ker
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank, ← Nat.cast_add,
    Nat.cast_inj, hr, hR] at hk
  have he : finrank ℤ (pure R tr) = finrank ℤ (LinearMap.ker f) := by
    apply le_antisymm
    · exact Submodule.finrank_mono (fun y hy => ((pure_mem tr y).mp hy).1)
    · refine LinearMap.finrank_le_of_isSMulRegular _ _
        (smul_right_injective R (two_ne_zero : (2 : ℤ) ≠ 0)) ?_
      intro x hx
      change tr x = 0 at hx
      exact (pure_mem _ _).mpr ⟨by rw [map_zsmul, hx, smul_zero], 0, x, by simp [two_smul]⟩
  exact finBasisOfFinrankEq ℤ _ (by omega)

#print axioms pureBasis
end PrimeTwists.Canonical
