module

public import PrimeTwists.Quadratic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Finite-place unramifiedness of the genus character

The subgroup on which the two signs agree fixes the product of the two
square roots. On that subgroup the common sign is trivial on inertia.
The integral test element (1 + √D)/2 ensures that a change of sign is
detected even at a place above two when D is a unit.
-/

namespace PrimeTwists

variable {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)

/-- Triviality of the restricted character on inertia at every finite
place, expressed on the algebraic closure of the rationals. -/
def GenusUnramified : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure ℚ) Γ),
    v (p : AlgebraicClosure ℚ) < 1 →
    ∀ g : GQ, (∀ x, v x ≤ 1 → v (g x - x) < 1) → qD.χ g = qd.χ g → qD.χ g = 1

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure ℚ) Γ)

/-- The integral generator satisfies θ² = θ + (D-1)/4. -/
theorem QuadraticAction.half_root_integral (hD : D ≡ 1 [ZMOD 4]) :
    v ((1 + qD.root) / 2) ≤ 1 := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hD.symm
  let θ := (1 + qD.root) / 2
  have he : θ ^ 2 = θ + (a : AlgebraicClosure ℚ) := by
    have hs : qD.root ^ 2 - 1 = 4 * (a : AlgebraicClosure ℚ) := by
      rw [qD.square]
      exact_mod_cast ha
    dsimp [θ]
    linear_combination hs / 4
  have hv : v (a : AlgebraicClosure ℚ) ≤ 1 := intCast_mem v.valuationSubring a
  change v θ ≤ 1
  by_contra! ht
  apply (lt_self_pow₀ ht (show 1 < (2 : ℕ) by decide)).not_ge
  rw [← map_pow, he]
  exact v.map_add_le le_rfl (hv.trans ht.le)

/-- If inertia negates the square root, the discriminant belongs to
the maximal ideal. The difference of conjugate generators is a root. -/
theorem QuadraticAction.lt_one_of_inertia_neg (hD : D ≡ 1 [ZMOD 4])
    (g : GQ) (hi : ∀ x, v x ≤ 1 → v (g x - x) < 1) (hχ : qD.χ g = -1) :
    v (D : AlgebraicClosure ℚ) < 1 := by
  have h := hi _ (qD.half_root_integral v hD)
  have he : g ((1 + qD.root) / 2) - (1 + qD.root) / 2 = -qD.root := by
    rw [map_div₀, map_add, map_one, map_ofNat, (qD.neg_iff g).mpr hχ]
    ring
  rw [he, Valuation.map_neg] at h
  rw [← qD.square, map_pow]
  exact pow_lt_one₀ zero_le h (by decide)

/-- Bézout excludes simultaneous membership in the maximal ideal.
This works for every value group, with no condition on the residue
characteristic or ramification degree. -/
theorem genus_inertia (hD : D ≡ 1 [ZMOD 4]) (hd : d ≡ 1 [ZMOD 4])
    (hc : D.natAbs.Coprime d.natAbs) (g : GQ) (hi : ∀ x, v x ≤ 1 → v (g x - x) < 1)
    (he : qD.χ g = qd.χ g) : qD.χ g = 1 := by
  rcases Int.units_eq_one_or (qD.χ g) with h | h
  · exact h
  have hvD := qD.lt_one_of_inertia_neg v hD g hi h
  have hvd := qd.lt_one_of_inertia_neg v hd g hi (he.symm.trans h)
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.mpr hc
  have ho : (a : AlgebraicClosure ℚ) * D + (b : AlgebraicClosure ℚ) * d = 1 := by
    exact_mod_cast hab
  exfalso
  apply lt_irrefl (1 : Γ)
  calc
    1 = v ((a : AlgebraicClosure ℚ) * D + (b : AlgebraicClosure ℚ) * d) := by rw [ho, map_one]
    _ < 1 := v.map_add_lt
      (by rw [map_mul]; exact mul_lt_of_le_one_of_lt (intCast_mem v.valuationSubring a) hvD)
      (by rw [map_mul]; exact mul_lt_of_le_one_of_lt (intCast_mem v.valuationSubring b) hvd)

theorem genus_unramified (hD : D ≡ 1 [ZMOD 4]) (hd : d ≡ 1 [ZMOD 4])
    (hc : D.natAbs.Coprime d.natAbs) : GenusUnramified qD qd := by
  intro _ _ Γ _ v _
  exact genus_inertia qD qd v hD hd hc

#print axioms GenusUnramified
#print axioms QuadraticAction.half_root_integral
#print axioms QuadraticAction.lt_one_of_inertia_neg
#print axioms genus_inertia
#print axioms genus_unramified

end PrimeTwists
