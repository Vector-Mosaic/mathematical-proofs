import PrimeTwists.OrderLatticeBasic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Unit groups of positive quadratic orders

The degree of the difference between a unit and 1 is at most four.
Reduction into a field of characteristic greater than three therefore
detects units faithfully. The integral trace bounds their possible orders.
-/

namespace PrimeTwists.Canonical

/-- Trace, degree, and a residue character suffice to determine all possible
sizes of the unit group, including when the ambient order is noncommutative. -/
theorem unit_orders {R k : Type} [Ring R] [CharZero R] [Field k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (hp : 3 < p) (t : R →+* k)
    (tr : R →+ ℤ) (deg : R → ℤ)
    (idn : ∀ y : R, y ^ 2 - (tr y : R) * y + (deg y : R) = 0)
    (pos : ∀ y : R, y ≠ 0 → 0 < deg y)
    (un : ∀ u : Rˣ, deg u = 1)
    (diff : ∀ y : R, deg (1 - y) = 1 - tr y + deg y) :
    ∃ f : Fintype Rˣ, @Fintype.card Rˣ f = 2 ∨ @Fintype.card Rˣ f = 4 ∨
      @Fintype.card Rˣ f = 6 := by
  have hzero : deg 0 = 0 := by simpa using idn 0
  have hpos (u : Rˣ) (hu : u ≠ 1) : 0 < deg (1 - (u : R)) :=
    pos _ (sub_ne_zero.mpr (fun h => hu (Units.ext h.symm)))
  have hsum (u : Rˣ) : deg (1 - (u : R)) + deg (1 - ↑(-u)) = 4 := by
    rw [diff, diff, un u, un (-u), Units.val_neg, map_neg]
    omega
  -- The kernel on units is trivial since p cannot divide a positive degree ≤ 4.
  let g := Units.map t.toMonoidHom
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_one g).mpr
    intro u hu
    have h₁ : t u = 1 := congrArg Units.val hu
    by_contra h
    have hd := hpos u h
    have hu' : 0 ≤ deg (1 - ↑(-u)) := by
      by_cases he : -u = 1
      · simp [he, hzero]
      exact (hpos _ he).le
    have ht : (deg (1 - (u : R)) : k) = 0 := by
      simpa [h₁] using congrArg t (idn (1 - (u : R)))
    have hdvd := Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff k p _).mp ht)
    have hple := Nat.le_of_dvd (by omega) hdvd
    have hp5 : 5 ≤ p := by
      have hprime : p.Prime := Fact.out
      have hne : p ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hprime
      omega
    have := hsum u
    omega
  -- The two signs of a unit exchange traces 1 and −1.
  have hcube (u : Rˣ) (h : tr u = -1) : u ^ 3 = 1 := by
    have he := idn u
    rw [un, h, Int.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] at he
    have hs : (u : R) ^ 2 = -(u : R) - 1 := by
      calc
        _ = ((u : R) ^ 2 + (u : R) + 1) - (u : R) - 1 := by abel
        _ = _ := by rw [he, zero_sub]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ, hs, sub_mul, neg_mul,
      ← sq, hs, one_mul]
    abel
  have hpow (u : Rˣ) : u ^ 4 = 1 ∨ u ^ 6 = 1 := by
    by_cases hu : u = 1
    · simp [hu]
    by_cases hv : -u = 1
    · left
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← neg_sq u, hv, one_pow, one_pow]
    have ha := hpos u hu
    have hb := hpos (-u) hv
    rw [diff, un] at ha
    rw [diff, un, Units.val_neg, map_neg] at hb
    have ht : tr u = -1 ∨ tr u = 0 ∨ tr u = 1 := by omega
    rcases ht with ht | ht | ht
    · right
      rw [show 6 = 3 * 2 from rfl, pow_mul, hcube u ht, one_pow]
    · have hs : u ^ 2 = -1 := by
        have he := idn u
        rw [un, ht, Int.cast_one, Int.cast_zero, zero_mul, sub_zero] at he
        apply Units.ext
        exact eq_neg_of_add_eq_zero_left he
      left
      rw [show 4 = 2 * 2 from rfl, pow_mul, hs, neg_sq, one_pow]
    · right
      have hc := hcube (-u) (by rw [Units.val_neg, map_neg, ht])
      rw [show 6 = 2 * 3 from rfl, pow_mul, ← neg_sq u, ← pow_mul,
        show 2 * 3 = 3 * 2 from rfl, pow_mul, hc, one_pow]
  let f : Rˣ →* rootsOfUnity 12 k := g.codRestrict _ (by
    intro u
    rw [mem_rootsOfUnity, ← map_pow]
    have he : u ^ 12 = 1 := by
      rcases hpow u with h | h
      · rw [show 12 = 4 * 3 from rfl, pow_mul, h, one_pow]
      · rw [show 12 = 6 * 2 from rfl, pow_mul, h, one_pow]
    rw [he, map_one])
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  let _ : Finite Rˣ := Finite.of_injective f hf
  let _ : Fintype Rˣ := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_injective f hf)
  rw [Nat.card_eq_fintype_card] at hu
  have heven : 2 ∣ Fintype.card Rˣ := by
    simpa [Units.orderOf_neg_one, ringChar.eq_zero] using
      (orderOf_dvd_card (x := (-1 : Rˣ)))
  have hle : orderOf u ≤ 6 := by
    rcases hpow u with h | h
    · exact (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h)).trans (by decide)
    · exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h)
  have := Fintype.card_pos (α := Rˣ)
  exact ⟨inferInstance, by omega⟩

#print axioms unit_orders

end PrimeTwists.Canonical

