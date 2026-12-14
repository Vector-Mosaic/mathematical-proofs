import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! A kernel criterion for a full matrix action modulo a prime. -/

namespace PrimeTwists.Canonical

/-- In rank four, a matrix action whose kernel is contained in the multiples
of the prime already realizes every two-by-two matrix over the residue field. -/
theorem full_of_saturated {R : Type} [Ring R] (b : Module.Basis (Fin 4) ℤ R)
    {r : ℕ} [Fact r.Prime] (f : R →+* Matrix (Fin 2) (Fin 2) (ZMod r))
    (h : ∀ x, f x = 0 → ∃ y, x = r • y) : Function.Surjective f := by
  let lift (v : Fin 4 → ZMod r) := b.equivFun.symm fun i => ((v i).val : ℤ)
  have hi : Function.Injective (f ∘ lift) := by
    intro v w hvw
    obtain ⟨y, hy⟩ := h (lift v - lift w) (by rw [map_sub, sub_eq_zero]; exact hvw)
    funext i
    have hi := congrArg (fun x => (b.equivFun x i : ZMod r)) hy
    simp only [lift, map_sub, map_nsmul, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Pi.smul_apply] at hi
    simp only [nsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul] at hi
    exact sub_eq_zero.mp hi
  have hb : Function.Bijective (f ∘ lift) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩
    rw [← Fintype.card_congr Matrix.of]
    simp [← pow_mul]
  exact hb.2.of_comp

#print axioms full_of_saturated

end PrimeTwists.Canonical
