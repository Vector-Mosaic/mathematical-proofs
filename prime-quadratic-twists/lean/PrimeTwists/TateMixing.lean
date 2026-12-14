module

public import PrimeTwists.ScalarMixing
public import PrimeTwists.Tate
public import PrimeTwists.Isogeny32

@[expose] public section

/-!
# Detecting an invariant two-adic line at level 32

Dividing out the common valuation gives a primitive vector. At every
level its reduction has exact order equal to that level, and an invariant
line makes the resulting geometric cyclic subgroup Galois-stable.
-/

noncomputable section

namespace PrimeTwists.Tate

open scoped Classical
open Matrix Kummer

variable (E : ShortCurve)

/-- A primitive vector projects to a point of full order at each level. -/
theorem tors_order_of_primitive (j : ℕ) {x : T} {i : Fin 2} (hi : x i = 1) :
    addOrderOf (tors E.model j (red j x)) = 2 ^ j := by
  let P := tors E.model j (red j x)
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      ((tors_kernel E.model j P).mpr ⟨red j x, rfl⟩)
  · have h : addOrderOf P • red j x = 0 := by
      apply tors_faithful E.model j
      rw [map_nsmul, map_zero]
      exact addOrderOf_nsmul_eq_zero P
    have he := congrFun h i
    change addOrderOf P • (PadicInt.toZModPow j (x i)) = (0 : ZMod (2 ^ j)) at he
    rw [hi, map_one, Nat.smul_one_eq_cast, ZMod.natCast_eq_zero_iff] at he
    exact he

/-- Failure of mixing would give a stable cyclic subgroup at every
power of two. The generator may be multiplied by a different integer
for each Galois element. -/
theorem stable_of_not_mixing (j : ℕ) (h : ¬ Mixing (ρ E.model)) :
    ∃ P : Points E.model, addOrderOf P = 2 ^ j ∧
      ∀ g : GQ, ∃ n : ℤ, act E.model g P = n • P := by
  unfold Mixing at h
  push Not at h
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨a, x, i, ha, hi, rfl⟩ := primitiveFactor hv
  have hs (g : GQ) : ρ E.model g *ᵥ x = (ρ E.model g *ᵥ x) i • x := by
    apply primitive_collinear hi
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [mul_zero]
    specialize h g
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  refine ⟨tors E.model j (red j x), tors_order_of_primitive E j hi, ?_⟩
  intro g
  let b := PadicInt.toZModPow j ((ρ E.model g *ᵥ x) i)
  refine ⟨(b.val : ℤ), ?_⟩
  rw [tors_equivariant, ← red_mulVec, hs g, ← map_zsmul]
  apply congrArg (tors E.model j)
  funext m
  change PadicInt.toZModPow j ((ρ E.model g *ᵥ x) i * x m) =
    (b.val : ℤ) • (PadicInt.toZModPow j (x m))
  rw [map_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- It suffices to exclude the single level 32. -/
theorem mixing_of_no_stable
    (hn : ∀ P : Points E.model, addOrderOf P = 32 →
      (∀ g : GQ, ∃ n : ℤ, act E.model g P = n • P) → False) :
    Mixing (ρ E.model) := by
  by_contra h
  obtain ⟨P, ho, hs⟩ := stable_of_not_mixing E 5 h
  exact hn P ho hs

/-- The absence of a rational cyclic subgroup of order 32 rules out
every invariant line in the geometric two-adic representation. -/
theorem mixing : Mixing (ρ E.model) :=
  mixing_of_no_stable E (Isogeny32.no_stable E)

#print axioms mixing
#print axioms tors_order_of_primitive
#print axioms stable_of_not_mixing
#print axioms mixing_of_no_stable

end PrimeTwists.Tate
