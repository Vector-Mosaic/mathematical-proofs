import ECPeriodKernel

/-!
# Dividing one primitive period

For a basis (ω₁, ω₂), adjoining ω₁/m gives a cyclic analytic kernel killed
by m. If this kernel contains a point of exact order m, its order and the
relative index of the two lattices are both m.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Elliptic.Specialize Complex
open scoped Classical WeierstrassCurve

variable {m : ℕ}

/-- Divide the first basis element while leaving the second unchanged. -/
def dividedPair (A : PeriodPair) (hm : m ≠ 0) : PeriodPair where
  ω₁ := A.ω₁ / m
  ω₂ := A.ω₂
  indep := by
    obtain ⟨hne, hi⟩ := linearIndependent_fin2.mp A.indep
    apply linearIndependent_fin2.mpr
    refine ⟨hne, ?_⟩
    intro r hr
    change r • A.ω₂ = A.ω₁ / m at hr
    apply hi ((m:ℝ)*r)
    change ((m:ℝ)*r) • A.ω₂ = A.ω₁
    rw [mul_smul, hr, Complex.real_smul, Complex.ofReal_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

theorem mem_dividedPair (A : PeriodPair) (hm : m ≠ 0) (z : ℂ) :
    z ∈ (dividedPair A hm).lattice ↔
      ∃ a b : ℤ, (a : ℂ) * (A.ω₁ / m) + (b : ℂ) * A.ω₂ = z :=
  PeriodPair.mem_lattice

theorem le_dividedPair (A : PeriodPair) (hm : m ≠ 0) :
    A.lattice ≤ (dividedPair A hm).lattice := by
  intro z hz
  obtain ⟨a,b,rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine (mem_dividedPair A hm _).mpr ⟨a*m,b,?_⟩
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

/-- A logarithm on the distinguished axis is a period of the enlarged
lattice as soon as its m-fold multiple is a period of the original one. -/
theorem axis_mem_dividedPair (A : PeriodPair) (hm : m ≠ 0) (z : ℂ)
    (h : ∃ a : ℤ, m • z = a • A.ω₁) : z ∈ (dividedPair A hm).lattice := by
  obtain ⟨a, ha⟩ := h
  refine (mem_dividedPair A hm _).mpr ⟨a,0,?_⟩
  rw [nsmul_eq_mul, zsmul_eq_mul] at ha
  rw [Int.cast_zero, zero_mul, add_zero, ← mul_div_assoc, ← ha,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm)]

private theorem kernel_dividedPair (L A : PeriodPair) (hA : A.lattice = L.lattice)
    (hm : m ≠ 0) :
    (dividedPair A hm).lattice.toAddSubgroup.map L.weierstrassPointHom =
      AddSubgroup.zmultiples (L.weierstrassPoint (A.ω₁/m)) := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a,b,rfl⟩ := (mem_dividedPair A hm z).mp hz
    have h₂ : A.ω₂ ∈ L.lattice := hA ▸ A.ω₂_mem_lattice
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨a, ?_⟩
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_add, map_zsmul, map_zsmul,
      L.weierstrassPointHom_apply, L.weierstrassPointHom_apply, L.weierstrassPoint_of_mem h₂,
      zsmul_zero, add_zero]
  · apply AddSubgroup.zmultiples_le.mpr
    exact ⟨A.ω₁ / m, (dividedPair A hm).ω₁_mem_lattice, rfl⟩

theorem index_dividedPair (L A : PeriodPair) (hA : A.lattice = L.lattice)
    (hm : m ≠ 0) (z : ℂ) (hz : z ∈ (dividedPair A hm).lattice)
    (ho : addOrderOf (L.weierstrassPoint z) = m) :
    L.lattice.toAddSubgroup.relIndex (dividedPair A hm).lattice.toAddSubgroup = m := by
  have hmem : L.weierstrassPoint z ∈
      (dividedPair A hm).lattice.toAddSubgroup.map L.weierstrassPointHom := ⟨z, hz, rfl⟩
  rw [kernel_dividedPair L A hA hm] at hmem
  rw [← L.ker_weierstrassPointHom, AddSubgroup.relIndex_ker, kernel_dividedPair L A hA hm,
    Nat.card_zmultiples]
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, L.nsmul_weierstrassPoint_eq_zero_iff,
      nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), ← hA]
    exact A.ω₁_mem_lattice
  · have h := addOrderOf_dvd_of_mem_zmultiples hmem
    rw [ho] at h
    exact h

#print axioms axis_mem_dividedPair
#print axioms index_dividedPair

end PrimeTwists.ShaProof
