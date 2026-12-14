module

public import PrimeTwists.Orientations

@[expose] public section

/-!
# The centralizer of a trace-zero CM element in a small unit group

In a characteristic-zero ring without zero divisors and with 2, 4 or 6
units, a non-scalar unit has trace u + u⁻¹ in {-1, 0, 1}. A positive
integer with a square root in the ring must be a square in the integers.
Indeed, a nontrivial Pell solution would otherwise produce a unit of
trace greater than two. This supplies the required exclusion of real
quadratic orders directly from the hypotheses on the ambient ring.

For a squarefree discriminant below -4, multiplying the CM element by
u - u⁻¹ rules out any such commuting non-scalar unit.
-/

namespace PrimeTwists
open Orientations

namespace OrderCentralizer

variable {R : Type*} [Ring R] [NoZeroDivisors R] [Fintype Rˣ]

/-- Lagrange's theorem and the factors of the fourth and sixth power
polynomials give a short list of possible traces. -/
theorem unit_cases
    (hs : Fintype.card Rˣ = 2 ∨ Fintype.card Rˣ = 4 ∨ Fintype.card Rˣ = 6) (u : Rˣ) :
    u = 1 ∨ u = -1 ∨
      ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ (u : R) + ((u⁻¹ : Rˣ) : R) = (t : R) := by
  by_cases h1 : u = 1
  · exact Or.inl h1
  by_cases hm : u = -1
  · exact Or.inr (Or.inl hm)
  have hne : (u : R) ≠ 1 := fun h => h1 (Units.ext h)
  have hneg : (u : R) ≠ -1 := fun h => hm (Units.ext h)
  have hn : (u : R) ^ 2 ≠ 1 := mt sq_eq_one_iff.mp (not_or.mpr ⟨hne, hneg⟩)
  have hp : (u : R) ^ Fintype.card Rˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have tr (t : ℤ) (ht : (u : R) ^ 2 + 1 = (t : R) * (u : R)) :
      (u : R) + ((u⁻¹ : Rˣ) : R) = (t : R) := by
    apply (Units.mul_left_inj u).mp
    rw [add_mul, Units.inv_mul, ← sq, ht]
  refine Or.inr (Or.inr ?_)
  rcases hs with hs | hs | hs
  · exact (hn (hs ▸ hp)).elim
  · rw [hs, show 4 = 2 * 2 by rfl, pow_mul, sq_eq_one_iff] at hp
    refine ⟨0, by decide, by decide, tr 0 ?_⟩
    rw [hp.resolve_left hn, neg_add_cancel, Int.cast_zero, zero_mul]
  · rw [hs, show 6 = 3 * 2 by rfl, pow_mul, sq_eq_one_iff] at hp
    rcases hp with hp | hp
    · have h : ((u : R) - 1) * ((u : R) ^ 2 + u + 1) = 0 := by
        calc
          _ = (u : R) ^ 3 - 1 := by noncomm_ring
          _ = 0 := sub_eq_zero.mpr hp
      have hq := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
      refine ⟨-1, by decide, by decide, tr (-1) ?_⟩
      rw [Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [← add_eq_zero_iff_eq_neg, add_right_comm]
      exact hq
    · have h : ((u : R) + 1) * ((u : R) ^ 2 - u + 1) = 0 := by
        calc
          _ = (u : R) ^ 3 + 1 := by noncomm_ring
          _ = 0 := by rw [hp, neg_add_cancel]
      have hq := (mul_eq_zero.mp h).resolve_left (mt add_eq_zero_iff_eq_neg.mp hneg)
      refine ⟨1, by decide, by decide, tr 1 ?_⟩
      rw [Int.cast_one, one_mul, ← sub_eq_zero, add_sub_right_comm]
      exact hq

variable [CharZero R]

/-- An embedded real quadratic square root would give a Pell unit with
trace 2a, a > 1. The small unit groups cannot contain such a unit. -/
theorem definite
    (hs : Fintype.card Rˣ = 2 ∨ Fintype.card Rˣ = 4 ∨ Fintype.card Rˣ = 6)
    (y : R) {n : ℤ} (hn : 0 < n) (hy : y ^ 2 = (n : R)) : IsSquare n := by
  by_contra hns
  obtain ⟨s, hx, _⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hn hns
  have h : (s.x : R) ^ 2 - ((s.y : R) * y) ^ 2 = 1 := by
    rw [(Int.cast_commute s.y y).mul_pow, hy, ← Int.cast_pow, ← Int.cast_pow,
      ← Int.cast_mul, mul_comm (s.y ^ 2) n, ← Int.cast_sub, s.prop, Int.cast_one]
  let u : Rˣ :=
    ⟨s.x + s.y * y, s.x - s.y * y, (Int.cast_commute s.x _).sq_sub_sq.symm.trans h,
      by rw [← (Int.cast_commute s.x _).mul_self_sub_mul_self_eq', ← sq, ← sq]; exact h⟩
  have hsum : (u : R) + ((u⁻¹ : Rˣ) : R) = ((2 * s.x : ℤ) : R) := by
    change (s.x + s.y * y) + (s.x - s.y * y) = _
    rw [Int.cast_mul, Int.cast_ofNat, two_mul]
    abel
  have hbound : ∃ t : ℤ, t ≤ 2 ∧ (u : R) + ((u⁻¹ : Rˣ) : R) = (t : R) := by
    rcases unit_cases hs u with hu | hu | ⟨t, _, ht, hu⟩
    · exact ⟨2, by decide, by simp [hu, one_add_one_eq_two]⟩
    · exact ⟨-2, by decide, by simp [hu, ← neg_add, one_add_one_eq_two]⟩
    · exact ⟨t, by omega, hu⟩
  obtain ⟨t, ht, he⟩ := hbound
  have := Int.cast_injective (α := R) (hsum.symm.trans he)
  omega

/-- A squarefree factor of a square must divide the complementary
factor as well, impossible when that factor is smaller. -/
theorem nonsquare_product {δ d : ℤ} (hδ : δ < -4) (hsq : Squarefree δ)
    (hlo : -4 ≤ d) (hhi : d < 0) : ¬IsSquare (δ * d) := by
  rintro ⟨z, hz⟩
  have hd : δ ∣ z ^ 2 := by rw [sq, ← hz]; exact dvd_mul_right _ _
  obtain ⟨w, rfl⟩ := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  have h : δ ∣ d := by
    refine ⟨w * w, mul_left_cancel₀ (by omega : δ ≠ 0) ?_⟩
    rw [hz]
    ring
  have hle := Int.le_of_dvd (show 0 < -d by omega) (show -δ ∣ -d by simpa using h)
  omega

/-- The centralizer consists exactly of the two signs. -/
theorem signs
    (hs : Fintype.card Rˣ = 2 ∨ Fintype.card Rˣ = 4 ∨ Fintype.card Rˣ = 6)
    {δ : ℤ} (hδ : δ < -4) (hsq : Squarefree δ)
    (x : R) (hx : x ^ 2 = (δ : R)) (g : Rˣ) :
    Commute (g : R) x ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    rcases unit_cases hs g with hu | hu | ⟨t, hlo, hhi, ht⟩
    · exact Or.inl hu
    · exact Or.inr hu
    let w : R := (g : R) - ((g⁻¹ : Rˣ) : R)
    have hw : w ^ 2 = ((t ^ 2 - 4 : ℤ) : R) := by
      calc
        _ = ((g : R) + ((g⁻¹ : Rˣ) : R)) ^ 2 -
            2 * ((g : R) * ((g⁻¹ : Rˣ) : R) + ((g⁻¹ : Rˣ) : R) * (g : R)) := by
              unfold w
              noncomm_ring
        _ = _ := by
          rw [ht, Units.mul_inv, Units.inv_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
          norm_num
    have hc : Commute x w := (hg.sub_left hg.units_inv_left).symm
    have hp : (x * w) ^ 2 = ((δ * (t ^ 2 - 4) : ℤ) : R) := by
      rw [hc.mul_pow, hx, hw, Int.cast_mul]
    have hd : t ^ 2 - 4 < 0 := by nlinarith
    have hns := nonsquare_product hδ hsq (show -4 ≤ t ^ 2 - 4 by nlinarith [sq_nonneg t]) hd
    exact (hns (definite hs (x * w) (mul_pos_of_neg_of_neg (by omega) hd) hp)).elim
  · rintro (rfl | rfl)
    · exact Commute.one_left _
    · exact (Commute.one_left _).neg_left

/-- The only units of the source are its two signs. -/
theorem order_signs {c : ℤ} (hc : 1 - 4 * c < -4) (u : (CMOrder c)ˣ) :
    u = 1 ∨ u = -1 := by
  obtain ⟨a, b, _, hab⟩ := Nat.card_eq_two_iff.mp (order_unit_card hc)
  have hall (w : (CMOrder c)ˣ) : w = a ∨ w = b := by
    have h : w ∈ ({a, b} : Set (CMOrder c)ˣ) := hab.symm ▸ Set.mem_univ w
    simpa using h
  have hn : (1 : (CMOrder c)ˣ) ≠ -1 := by
    intro h
    have hm := congrArg (fun v : (CMOrder c)ˣ => v.val.re) h
    change (1 : ℤ) = -1 at hm
    norm_num at hm
  have h1 := hall 1
  have h2 := hall (-1)
  have hu := hall u
  grind

end OrderCentralizer

/-- Embed the two CM units as the corresponding signs. Its image is
the entire centralizer of the trace-zero element in the unit group. -/
theorem unit_centralizer {R : Type*} [Ring R] [CharZero R] [NoZeroDivisors R] [Fintype Rˣ]
    (hs : Fintype.card Rˣ = 2 ∨ Fintype.card Rˣ = 4 ∨ Fintype.card Rˣ = 6)
    {c : ℤ} (hc : 1 - 4 * c < -4) (hsq : Squarefree (1 - 4 * c)) (x : R)
    (hx : x ^ 2 = ((1 - 4 * c : ℤ) : R)) :
    ∃ f : (CMOrder c)ˣ → Rˣ, Function.Injective f ∧
      ∀ g : Rˣ, Commute (g : R) x ↔ g ∈ Set.range f := by
  classical
  let f (u : (CMOrder c)ˣ) : Rˣ := if u = 1 then 1 else -1
  have h1 : f 1 = 1 := ite_eq_left rfl
  have h2 : f (-1) = -1 := by
    apply ite_eq_right
    intro h
    have hm := congrArg (fun v : (CMOrder c)ˣ => v.val.re) h
    change (-1 : ℤ) = 1 at hm
    norm_num at hm
  have hn : (1 : Rˣ) ≠ -1 := by
    intro h
    have he := congrArg Units.val h
    change (1 : R) = -1 at he
    have htwo : (2 : R) = 0 := by rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg]; exact he
    exact two_ne_zero htwo
  refine ⟨f, ?_, fun g => ?_⟩
  · intro u v h
    rcases OrderCentralizer.order_signs hc u with rfl | rfl <;>
      rcases OrderCentralizer.order_signs hc v with rfl | rfl <;> grind
  · rw [OrderCentralizer.signs hs hc hsq x hx]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, h1⟩
      · exact ⟨-1, h2⟩
    · rintro ⟨u, rfl⟩
      rcases OrderCentralizer.order_signs hc u with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2

#print axioms OrderCentralizer.unit_cases
#print axioms OrderCentralizer.definite
#print axioms OrderCentralizer.nonsquare_product
#print axioms OrderCentralizer.signs
#print axioms unit_centralizer

end PrimeTwists
