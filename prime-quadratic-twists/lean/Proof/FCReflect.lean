import FCBase
import HTauOrder
import ECLevelSplit

/-!
# Reflection on arbitrary cyclic pairs

Normalize the source marking to 1/n. Its cyclic subgroup of order n
exhausts the kernel by the lattice index. In these coordinates the
quotient lattice is ℤτ + (1/n)ℤ, and division by τ puts it in Fricke form.
The condition on the dual marking makes it an integral multiple of
the new 1/n. Its exact order then makes this a generator.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Elliptic Elliptic.Specialize Hecke UpperHalfPlane TauCeti Isogeny
open scoped Classical WeierstrassCurve UpperHalfPlane

variable {B : ShortCurve} {n : ℕ} [NeZero n]

private theorem zmul_point (L : PeriodPair) (k : ℤ) (z : ℂ) :
    k • L.weierstrassPoint z = L.weierstrassPoint ((k : ℂ) * z) := by
  simpa only [PeriodPair.weierstrassPointHom_apply, zsmul_eq_mul] using
    (map_zsmul L.weierstrassPointHom k z).symm

/-- The full inverse image of the target lattice consists of the source
periods translated by multiples of the kernel generator. -/
private theorem cyclic_preimage (L M : PeriodPair) (u : ℂˣ) (t : ℂ)
    (hl : (u • L).lattice ≤ M.lattice)
    (hi : (u • L).lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = n)
    (ht : addOrderOf (L.weierstrassPoint t) = n)
    (hu : (u : ℂ) * t ∈ M.lattice) (x : ℂ) :
    (u : ℂ) * x ∈ M.lattice ↔ ∃ k : ℤ, x - k * t ∈ L.lattice := by
  obtain ⟨e, hd, he, _⟩ := period_hom L M u
    (fun y hy ↦ hl ((mem_scaled L u _).mpr ⟨y, hy, rfl⟩))
  simp only [Hom.pointMap_ofIsogeny_eq_toPointHom] at he
  have hcard := e.card_ker_toPointHom_eq_degree.trans (hd.trans hi)
  have : Finite e.toPointHom.ker := Nat.finite_of_card_ne_zero (hcard.trans_ne (NeZero.ne n))
  have hker : AddSubgroup.zmultiples (L.weierstrassPoint t) = e.toPointHom.ker := by
    apply AddSubgroup.eq_of_le_of_card_ge
    · exact AddSubgroup.zmultiples_le.mpr ((he t).trans (M.weierstrassPoint_of_mem hu))
    · rw [hcard, Nat.card_zmultiples, ht]
  rw [← M.weierstrassPoint_eq_zero_iff, ← he, ← AddMonoidHom.mem_ker, ← hker,
    AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun k ↦ by
    rw [zmul_point, eq_comm, L.weierstrassPoint_eq_weierstrassPoint_iff]

private theorem fricke_coe (τ : ℍ) :
    ((frickeGL ℝ n • τ : ℍ) : ℂ) = -1 / ((n : ℂ) * τ) := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom]

private theorem standard_lattice (τ : ℍ) (z : ℂ) :
    z ∈ τ.periodPair.lattice ↔ ∃ a b : ℤ, (a : ℂ) * τ + b = z := by
  simp only [PeriodPair.mem_lattice, periodPair_ω₁, periodPair_ω₂, mul_one]

private theorem fricke_member (τ : ℍ) (y : ℂ) :
    y / τ ∈ (frickeGL ℝ n • τ).periodPair.lattice ↔
      ∃ k : ℤ, y - k * (1 / (n : ℂ)) ∈ τ.periodPair.lattice := by
  rw [standard_lattice, fricke_coe]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨-a, (standard_lattice _ _).mpr ⟨b, 0, ?_⟩⟩
    rw [(div_eq_iff τ.ne_zero).mp h.symm]
    push_cast
    field_simp [τ.ne_zero]
    ring
  · rintro ⟨k,hk⟩
    obtain ⟨a,b,h⟩ := (standard_lattice _ _).mp hk
    refine ⟨-(b * n + k), a, ?_⟩
    rw [← eq_sub_iff_add_eq.mp h]
    push_cast
    field_simp [τ.ne_zero]
    ring


private theorem fricke_scale (L M : PeriodPair) (τ : ℍ) (c u r : ℂˣ) (t : ℂ)
    (hc : (c • L).lattice = τ.periodPair.lattice)
    (ht : (c : ℂ) * t = 1 / (n : ℂ))
    (hr : ∀ x : ℂ, (r : ℂ) * ((u : ℂ) * x) = (c : ℂ) * x / τ)
    (hk : ∀ x : ℂ, (u : ℂ) * x ∈ M.lattice ↔ ∃ k : ℤ, x - k * t ∈ L.lattice) :
    (r • M).lattice = (frickeGL ℝ n • τ).periodPair.lattice := by
  ext y
  have hy : (r : ℂ) * ((u : ℂ) * (y / ((r : ℂ) * u))) = y := by
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero r.ne_zero u.ne_zero)]
  rw [← hy, PeriodPair.mul_mem_lattice_smul_iff, hk, hr, fricke_member]
  apply exists_congr
  intro k
  rw [← hc, ← ht, ← PeriodPair.mul_mem_lattice_smul_iff L c, mul_sub, mul_left_comm (c : ℂ)]

private theorem dual_multiple (L : PeriodPair) (τ : ℍ) (c u r : ℂˣ) (w : ℂ)
    (hc : (c • L).lattice = τ.periodPair.lattice)
    (hr : ∀ x : ℂ, (r : ℂ) * ((u : ℂ) * x) = (c : ℂ) * x / τ)
    (hw : (n : ℂ) * w ∈ (u • L).lattice) :
    ∃ a : ℤ, (frickeGL ℝ n • τ).periodPair.weierstrassPoint ((r : ℂ) * w) =
      a • (frickeGL ℝ n • τ).periodPair.weierstrassPoint (1 / (n : ℂ)) := by
  obtain ⟨x, hx, he⟩ := (mem_scaled _ _ _).mp hw
  have h : (c : ℂ) * x ∈ τ.periodPair.lattice := by
    rw [← hc, PeriodPair.mul_mem_lattice_smul_iff]
    exact hx
  obtain ⟨a,b,hab⟩ := (standard_lattice _ _).mp h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hy : (r : ℂ) * w = ((a : ℂ) * τ + b) / τ / n := by
    rw [hab, ← hr, he, mul_left_comm, mul_div_cancel_left₀ _ hn]
  refine ⟨a, ?_⟩
  rw [hy, zmul_point, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff,
    standard_lattice, fricke_coe]
  refine ⟨-b, 0, ?_⟩
  push_cast
  field_simp [τ.ne_zero]
  ring

private theorem normalized_value (P : Parameter B n) (L : PeriodPair) (τ : ℍ) (c : ℂˣ) (z : ℂ)
    (hc : (c • L).lattice = τ.periodPair.lattice)
    (hz : addOrderOf (L.weierstrassPoint z) = n)
    (hm : ∃ a : ℤ, τ.periodPair.weierstrassPoint ((c : ℂ) * z) =
      a • τ.periodPair.weierstrassPoint (1 / (n : ℂ))) :
    P.value L.ellipticLatticeModel (L.weierstrassPoint z) = atTau P τ := by
  obtain ⟨e,hd,he,_⟩ := period_hom L τ.periodPair c (by
    intro x hx
    rw [← hc, PeriodPair.mul_mem_lattice_smul_iff]
    exact hx)
  rw [hc, AddSubgroup.relIndex_self] at hd
  have hu := preserved_order e (by rw [hd]; exact Nat.coprime_one_left n) _ hz
  rw [he] at hu
  have ht := atTau_order τ (NeZero.ne n)
  obtain ⟨k,hk,h⟩ := unit_multiple ht hu hm
  rw [← P.iso _ _ e hd _ hz, he, h]
  exact P.generator _ _ ht k hk


/-- A common translation in the Fricke formula on the upper half-plane
gives the very same translation for arbitrary dual cyclic markings. -/
theorem reflects_of_tau (P : Parameter B n) (s : ℤˣ)
    (h : ∃ R, ∀ τ : ℍ, atTau P (frickeGL ℝ n • τ) = (-(s : ℤ)) • atTau P τ + R) :
    Reflects P s := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, ?_⟩
  intro L M u z w hl hi hz hw huz huw
  obtain ⟨τ,c,t,hc,hzt,ht⟩ := marked_tau_scale L (L.weierstrassPoint z) hz (NeZero.ne n)
  rw [hzt] at hz ⊢
  have hut : (u : ℂ) * t ∈ M.lattice := by
    have hsub := L.weierstrassPoint_eq_weierstrassPoint_iff.mp hzt.symm
    have hm := hl ((mem_scaled L u _).mpr ⟨t - z, hsub, rfl⟩)
    rw [mul_sub] at hm
    simpa only [sub_add_cancel] using M.lattice.add_mem hm huz
  let r := c / u / Units.mk0 _ τ.ne_zero
  have hr (x : ℂ) : (r : ℂ) * ((u : ℂ) * x) = (c : ℂ) * x / τ := by
    simp only [r, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [u.ne_zero, τ.ne_zero]
  have hrM := fricke_scale L M τ c u r t hc ht hr (cyclic_preimage L M u t hl hi hz hut)
  rw [normalized_value P M _ r w hrM hw (dual_multiple L τ c u r w hc hr huw),
    normalized_value P L τ c t hc hz ⟨1, by rw [ht, one_smul]⟩]
  exact hR τ

#print axioms reflects_of_tau

end PrimeTwists.ModularMap
