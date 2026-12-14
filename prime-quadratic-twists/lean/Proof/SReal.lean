import SCLReal
import SCLAxis
import SCLSign

/-!
# Signed points of odd torsion

Projecting a logarithm to a conjugation eigenspace doubles its point.
On either axis the projected logarithms of points killed by m are
multiples of a single period divided by m.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Elliptic.Specialize Complex
open scoped Classical ComplexConjugate WeierstrassCurve

/-- Each sign of conjugation on odd m-torsion occurs on at most m points. -/
theorem card_fixed_odd (E : ShortCurve) {m : ℕ} (hm : Odd m) (ε : ℤˣ) :
    Nat.card {X : Tate.Points E.model //
      m • X = 0 ∧ Tate.act E.model cc X = (ε : ℤ) • X} ≤ m := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hs : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  obtain ⟨L, hL, hc⟩ := real_lattice E
  obtain ⟨A, hA, ha⟩ := axis_basis L hc (ε : ℤ) hs
  let T := {X : Tate.Points E.model //
    m • X = 0 ∧ Tate.act E.model cc X = (ε : ℤ) • X}
  let P := L.weierstrassPoint (A.ω₁ / (m : ℂ))
  have hd : addOrderOf P ∣ m := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    change m • L.weierstrassPoint (A.ω₁ / (m : ℂ)) = 0
    rw [L.nsmul_weierstrassPoint_eq_zero_iff, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm0), ← hA]
    exact A.ω₁_mem_lattice
  have aux (X : T) : ∃ R : AddSubgroup.zmultiples P,
      HEq R.val (embed E ((2 : ℕ) • X.val)) := by
    obtain ⟨z, hz, hconj⟩ := real_log E L hL hc X.val
    obtain ⟨w, hw, hQ⟩ := project_log E L hL X.val (ε : ℤ) hs X.property.2 z hz hconj
    have hmw : m • w ∈ L.lattice := by
      rw [← L.nsmul_weierstrassPoint_eq_zero_iff, ← addOrderOf_dvd_iff_nsmul_eq_zero,
        log_order E L hL _ w hQ, addOrderOf_dvd_iff_nsmul_eq_zero,
        smul_comm, X.property.1, nsmul_zero]
    have hew : conj (m • w) = (ε : ℤ) • m • w := by rw [map_nsmul, hw, smul_comm]
    obtain ⟨k, hk⟩ := ha _ hmw hew
    have he : k • (A.ω₁ / (m : ℂ)) = w := by
      rw [nsmul_eq_mul, zsmul_eq_mul] at hk
      rw [zsmul_eq_mul, ← mul_div_assoc, ← hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm0)]
    refine ⟨⟨L.weierstrassPoint w, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩⟩, hQ⟩
    change k • L.weierstrassPoint (A.ω₁ / (m : ℂ)) = L.weierstrassPoint w
    rw [← L.weierstrassPointHom_apply, ← map_zsmul, he, L.weierstrassPointHom_apply]
  choose f hf using aux
  have hi : Function.Injective f := by
    intro X Y h
    have h₂ : (2 : ℕ) • X.val = (2 : ℕ) • Y.val := by
      have hx := hf X
      rw [h] at hx
      exact embed_injective E (eq_of_heq (hx.symm.trans (hf Y)))
    have dbl (x y : Tate.Points E.model) (hx : m • x = 0) (hy : m • y = 0)
        (he : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
      obtain ⟨r, hr⟩ := hm
      rw [hr, add_smul, one_smul, mul_comm 2 r, mul_smul, he] at hx
      rw [hr, add_smul, one_smul, mul_comm 2 r, mul_smul] at hy
      exact add_left_cancel (hx.trans hy.symm)
    exact Subtype.ext (dbl _ _ X.property.1 Y.property.1 h₂)
  have hP : Nat.card (AddSubgroup.zmultiples P) ≠ 0 := by
    rw [Nat.card_zmultiples]
    exact fun h => hm0 (by simpa [h] using hd)
  let _ : Finite (AddSubgroup.zmultiples P) := Nat.finite_of_card_ne_zero hP
  exact (Nat.card_le_card_of_injective f hi).trans (by
    rw [Nat.card_zmultiples]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)

#print axioms card_fixed_odd

end PrimeTwists.ShaProof
