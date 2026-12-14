import SCLDivide
import SCLAxis
import SUD

/-!
# Two fixed period directions suffice

The lattice and the sign of conjugation determine a primitive period.
Choose the two bases before selecting a torsion point. Taking the maximum
of their decay thresholds gives a bound independent of the point.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Complex
open scoped Classical ComplexConjugate WeierstrassCurve

private theorem axis_threshold (L : PeriodPair)
    (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (C : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ K : ℕ, ∀ (m : ℕ) (w : ℂ), K < m → conj w = s • w →
      addOrderOf (L.weierstrassPoint w) = m →
      ∃ M : PeriodPair, L.lattice ≤ M.lattice ∧
        L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = m ∧ w ∈ M.lattice ∧
        C * (m:ℝ)^12 * ‖M.ellipticLatticeModel.Δ‖ < 1 := by
  obtain ⟨A, hA, ha⟩ := axis_basis L hc s hs
  obtain ⟨K, hK⟩ := discriminant_small A C
  refine ⟨K, ?_⟩
  intro m w hm hw ho
  have hn := (lt_of_le_of_lt (Nat.zero_le K) hm).ne'
  have hper : m • w ∈ L.lattice := by
    rw [← L.nsmul_weierstrassPoint_eq_zero_iff, ← ho, addOrderOf_nsmul_eq_zero]
  have haxis : conj (m • w) = s • m • w := by
    rw [map_nsmul, hw, smul_comm]
  have hmem := axis_mem_dividedPair A hn w (ha _ hper haxis)
  refine ⟨dividedPair A hn, ?_, index_dividedPair L A hA hn w hmem ho, hmem,
    hK m _ hm (mem_dividedPair A hn)⟩
  rw [← hA]
  exact le_dividedPair A hn

/-- Every point above the threshold with a real or imaginary logarithm
would give a quotient discriminant below the indicated lower bound. -/
theorem two_axis_threshold (L : PeriodPair)
    (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (C : ℝ) :
    ∃ K : ℕ, ∀ (s : ℤ), s = 1 ∨ s = -1 → ∀ (m : ℕ) (w : ℂ), K < m →
      conj w = s • w → addOrderOf (L.weierstrassPoint w) = m →
      ∃ M : PeriodPair, L.lattice ≤ M.lattice ∧
        L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = m ∧ w ∈ M.lattice ∧
        C * (m:ℝ)^12 * ‖M.ellipticLatticeModel.Δ‖ < 1 := by
  obtain ⟨K₁, h₁⟩ := axis_threshold L hc C 1 (Or.inl rfl)
  obtain ⟨K₂, h₂⟩ := axis_threshold L hc C (-1) (Or.inr rfl)
  refine ⟨max K₁ K₂, ?_⟩
  intro s hs m w hm
  rcases hs with rfl | rfl
  · exact h₁ m w ((le_max_left K₁ K₂).trans_lt hm)
  · exact h₂ m w ((le_max_right K₁ K₂).trans_lt hm)

#print axioms two_axis_threshold

end PrimeTwists.ShaProof
