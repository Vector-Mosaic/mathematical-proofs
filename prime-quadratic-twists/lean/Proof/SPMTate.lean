import SPMFinite
import SPTBasic
import SCLBound
import PrimeTwists.Isogeny32

/-!
# Mixing of the full Tate representation

A fixed primitive vector on an invariant line would reduce to generators
of stable cyclic groups at every level. For odd primes these orders exceed
the uniform bound from the quotient discriminant. For two it suffices to
use the obstruction at order 32.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Matrix
open scoped Classical WeierstrassCurve

variable (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The unit coordinate detects the exact order even at level zero. -/
theorem tors_order_of_primitive (j : ℕ) {x : Fin 2 → ℤ_[ℓ]} {i : Fin 2} (hi : x i = 1) :
    addOrderOf (tors E ℓ j (red ℓ j x)) = ℓ ^ j := by
  let P := tors E ℓ j (red ℓ j x)
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      ((tors_kernel E ℓ j P).mpr ⟨red ℓ j x, rfl⟩)
  · have h : addOrderOf P • red ℓ j x = 0 := by
      apply tors_faithful E ℓ j
      rw [map_nsmul, map_zero]
      exact addOrderOf_nsmul_eq_zero P
    have he := congrFun h i
    change addOrderOf P • (PadicInt.toZModPow j (x i)) = (0 : ZMod (ℓ ^ j)) at he
    rw [hi, map_one, Nat.smul_one_eq_cast, ZMod.natCast_eq_zero_iff] at he
    exact he

/-- Reduction of a scalar multiple of a fixed vector. -/
theorem tors_of_multiple (j : ℕ) (g : GQ) (x : Fin 2 → ℤ_[ℓ]) (a : ℤ_[ℓ])
    (he : ρ E ℓ g *ᵥ x = a • x) :
    Tate.act E.model g (tors E ℓ j (red ℓ j x)) =
      (PadicInt.toZModPow j a).val • tors E ℓ j (red ℓ j x) := by
  rw [tors_equivariant, ← red_mulVec, he, ← map_nsmul]
  apply congrArg (tors E ℓ j)
  funext i
  change PadicInt.toZModPow j (a * x i) =
    (PadicInt.toZModPow j a).val • (PadicInt.toZModPow j (x i))
  rw [map_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem stable_of_not_mixing (j : ℕ) (h : ¬ Mixing (ρ E ℓ)) :
    ∃ P : Tate.Points E.model, addOrderOf P = ℓ ^ j ∧
      ∀ g : GQ, Tate.act E.model g P ∈ AddSubgroup.zmultiples P := by
  unfold Mixing at h
  push Not at h
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨a, x, i, ha, hi, rfl⟩ := Mixing.primitiveFactor hv
  refine ⟨tors E ℓ j (red ℓ j x), tors_order_of_primitive E ℓ j hi, ?_⟩
  intro g
  have hs : ρ E ℓ g *ᵥ x = (ρ E ℓ g *ᵥ x) i • x := by
    apply Mixing.primitive_collinear hi
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [mul_zero]
    specialize h g
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  rw [tors_of_multiple E ℓ j g x _ hs]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

/-- The geometric ℓ-adic representation moves every nonzero rational line. -/
theorem mixing : Mixing (ρ E ℓ) := by
  by_contra h
  by_cases h₂ : ℓ = 2
  · subst ℓ
    obtain ⟨P, ho, hs⟩ := stable_of_not_mixing E 2 5 h
    refine Isogeny32.no_stable E P ho ?_
    intro g
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs g)
    exact ⟨n, hn.symm⟩
  · have hp : ℓ.Prime := Fact.out
    obtain ⟨K, hK⟩ := stable_bound E
    obtain ⟨P, ho, hs⟩ := stable_of_not_mixing E ℓ K h
    have hgt : K < ℓ ^ K := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le K)
    exact hgt.not_ge (hK ℓ K hp h₂ P ho hs)

/-- A scalar matrix gives an actual scalar on every torsion point,
including those whose order is smaller than the specified level. -/
theorem tors_of_scalar (j : ℕ) (g : GQ) (a : ℤ_[ℓ])
    (he : ρ E ℓ g = a • 1) (X : Tate.Points E.model) (hX : (ℓ^j:ℕ) • X = 0) :
    Tate.act E.model g X = (PadicInt.toZModPow j a).val • X := by
  obtain ⟨v, rfl⟩ := (tors_kernel E ℓ j X).mp hX
  obtain ⟨x, rfl⟩ := surjective_red ℓ j v
  exact tors_of_multiple E ℓ j g x a (by rw [he, smul_mulVec, one_mulVec])

#print axioms tors_order_of_primitive
#print axioms stable_of_not_mixing
#print axioms mixing
#print axioms tors_of_scalar

end PrimeTwists.ShaProof
