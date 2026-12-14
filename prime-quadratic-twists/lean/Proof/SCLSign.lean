import FCBase
import ECPeriodKernel

/-!
# Real and imaginary logarithms of invariant cyclic groups

Conjugation on a stable group of odd prime-power order acts by a sign.
Projecting a logarithm to that sign eigenspace represents twice the point.
Doubling preserves the exact order and stability.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Elliptic.Specialize Complex
open scoped Classical ComplexConjugate WeierstrassCurve

/-- An involution of a cyclic group of odd prime-power order is a sign. -/
private theorem sign_of_square {p j : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {n : ℤ} (h : (p:ℤ)^j ∣ (n-1)*(n+1)) :
    (p:ℤ)^j ∣ n-1 ∨ (p:ℤ)^j ∣ n+1 := by
  have hprime := Nat.prime_iff_prime_int.mp hp
  by_cases h₁ : (p:ℤ) ∣ n-1
  · have h₂ : ¬ (p:ℤ) ∣ n+1 := by
      intro had
      have hd := dvd_sub had h₁
      rw [show n+1-(n-1) = 2 by ring] at hd
      have hd' : p ∣ 2 := by exact_mod_cast hd
      exact ((Nat.dvd_prime Nat.prime_two).mp hd').elim hp.ne_one hp₂
    exact Or.inl (hprime.pow_dvd_of_dvd_mul_right j h₂ h)
  · exact Or.inr (hprime.pow_dvd_of_dvd_mul_left j h₁ h)

theorem stable_cc_sign (E : ShortCurve) {p j : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (P : Tate.Points E.model) (ho : addOrderOf P = p^j)
    (hs : ∀ g : GQ, Tate.act E.model g P ∈ AddSubgroup.zmultiples P) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Tate.act E.model cc P = s • P := by
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs cc)
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have h₁ : Tate.act E.model 1 P = P := WeierstrassCurve.Affine.Point.map_id P
  have h : n • n • P = P := by
    rw [hn, ← map_zsmul, hn, ← Tate.act_mul, hc, h₁]
  have hd : (addOrderOf P : ℤ) ∣ (n-1)*(n+1) := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, show (n-1)*(n+1) = n*n-1 by ring,
      sub_smul, mul_smul, h, one_smul, sub_self]
  rw [ho, Nat.cast_pow] at hd
  rcases sign_of_square hp hp₂ hd with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [← hn, ← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, ho, Nat.cast_pow]
    exact hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← hn, ← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, ho, Nat.cast_pow,
      sub_neg_eq_add]
    exact hneg

theorem stable_double (E : ShortCurve) (P : Tate.Points E.model)
    (hs : ∀ g : GQ, Tate.act E.model g P ∈ AddSubgroup.zmultiples P) :
    ∀ g : GQ, ∃ n : ℤ, Tate.act E.model g ((2:ℕ) • P) = n • ((2:ℕ) • P) := by
  intro g
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs g)
  exact ⟨n, by rw [map_nsmul, ← hn, smul_comm]⟩

theorem order_double (E : ShortCurve) (P : Tate.Points E.model) {m : ℕ}
    (ho : addOrderOf P = m) (hm : Odd m) : addOrderOf ((2:ℕ) • P) = m := by
  rw [addOrderOf_nsmul' P two_ne_zero, ho, (Nat.coprime_two_right.mpr hm).gcd_eq_one,
    Nat.div_one]

private theorem heq_project {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
    (h : W = V) {P Q : W.toAffine.Point} {P' Q' : V.toAffine.Point}
    (h₁ : HEq P P') (h₂ : HEq Q Q') (s : ℤ) :
    HEq (P + s • Q) (P' + s • Q') := by
  subst V
  rw [eq_of_heq h₁, eq_of_heq h₂]

private theorem heq_order {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
    (h : W = V) {P : W.toAffine.Point} {Q : V.toAffine.Point} (he : HEq P Q) :
    addOrderOf P = addOrderOf Q := by
  subst V
  rw [eq_of_heq he]

theorem log_order (E : ShortCurve) (L : PeriodPair) (hL : L.ellipticLatticeModel = E.model⁄ℂ)
    (P : Tate.Points E.model) (z : ℂ) (hz : HEq (L.weierstrassPoint z) (embed E P)) :
    addOrderOf (L.weierstrassPoint z) = addOrderOf P :=
  (heq_order hL hz).trans (addOrderOf_injective (embed E) (embed_injective E) P)

/-- The projection z + s·conj(z) lies on the axis of sign s. Its point
is twice P since both s and conjugation act by the same sign on P. -/
theorem project_log (E : ShortCurve) (L : PeriodPair)
    (hL : L.ellipticLatticeModel = E.model⁄ℂ) (P : Tate.Points E.model)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hP : Tate.act E.model cc P = s • P)
    (z : ℂ) (hz : HEq (L.weierstrassPoint z) (embed E P))
    (hc : HEq (L.weierstrassPoint (conj z)) (embed E (Tate.act E.model cc P))) :
    ∃ w : ℂ, conj w = s • w ∧ HEq (L.weierstrassPoint w) (embed E ((2:ℕ) • P)) := by
  have hs₂ : s*s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨z + s • conj z, ?_, ?_⟩
  · rw [map_add, map_zsmul, conj_conj, smul_add, ← mul_smul, hs₂, one_smul, add_comm]
  · have he := heq_project hL hz hc s
    rw [hP, map_zsmul, ← mul_smul, hs₂, one_smul, ← two_nsmul, ← map_nsmul] at he
    rw [L.weierstrassPoint_add, ← L.weierstrassPointHom_apply (s • conj z), map_zsmul,
      L.weierstrassPointHom_apply]
    exact he

#print axioms stable_cc_sign
#print axioms order_double
#print axioms project_log

end PrimeTwists.ShaProof
