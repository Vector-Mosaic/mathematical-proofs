/-
Portions adapted from TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified to use the prime-twist lattice model and a degree-one isogeny.
-/
import ECPeriodHom
import TCTorsion
import HPrimitive

/-!
# Putting the marked point at 1/n

After a homothety from a general lattice to the lattice of an upper
half-plane parameter, represent the marked point by (a τ + b)/n.
Its exact order makes this vector primitive modulo n. Completing a lift
of the vector to a modular matrix gives a second homothety, and the
product induces one algebraic isogeny of degree one.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Elliptic.Specialize Complex UpperHalfPlane TauCeti Isogeny
open scoped Classical UpperHalfPlane WeierstrassCurve MatrixGroups

variable {n : ℕ}

/-- A divisor common to a, b, n shortens the annihilating multiple. -/
private theorem primitive_of_order (τ : ℍ) (a b : ℤ) (hn : n ≠ 0)
    (ht : addOrderOf (τ.periodPair.weierstrassPoint ((a * τ + b) / n)) = n) :
    Nat.Coprime (Int.gcd a b) n := by
  let d := Nat.gcd (Int.gcd a b) n
  have hd : d ∣ n := Nat.gcd_dvd_right _ _
  have hg : d ∣ Int.gcd a b := Nat.gcd_dvd_left _ _
  obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr (hg.trans (Int.gcd_dvd_natAbs_left a b))
  obtain ⟨v, hv⟩ := Int.natCast_dvd.mpr (hg.trans (Int.gcd_dvd_natAbs_right a b))
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd
    (Nat.pos_of_ne_zero hn)).ne'
  have he : ((n / d : ℕ) : ℂ) * ((a * (τ : ℂ) + b) / n) = u * τ + v := by
    rw [Nat.cast_div hd hd', hu, hv]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hn]
  have hzero : (n / d) • τ.periodPair.weierstrassPoint ((a * τ + b) / n) = 0 := by
    rw [PeriodPair.nsmul_weierstrassPoint, PeriodPair.weierstrassPoint_eq_zero_iff, he]
    exact intCast_mul_add_intCast_mem_lattice_periodPair τ u v
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hzero
  rw [ht] at hdvd
  have hdiv := Nat.dvd_antisymm (Nat.div_dvd_of_dvd hd) hdvd
  exact (Nat.div_eq_self.mp hdiv).resolve_left hn

private theorem point_as_denom (τ : ℍ) (T : τ.periodPair.ellipticLatticeModel.toAffine.Point)
    (ht : addOrderOf T = n) (hn : n ≠ 0) :
    ∃ γ : SL(2, ℤ), T = τ.periodPair.weierstrassPoint (denom γ τ / n) := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨l, hl⟩ := τ.periodPair.exists_weierstrassPoint_div_eq_of_nsmul_eq_zero n
    (P := T) (by rw [← ht, addOrderOf_nsmul_eq_zero])
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp l.property
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hab
  rw [← hab] at hl
  obtain ⟨γ, ha, hb⟩ := primitive_lift hn a b (primitive_of_order τ a b hn (hl.symm ▸ ht))
  refine ⟨γ, ?_⟩
  rw [← hl, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
  have hm : (Int.cast : ℤ → ZMod n) ∘ ![a - γ 1 0, b - γ 1 1] = 0 := by
    ext i
    fin_cases i <;> simp [ha, hb]
  convert div_mem_lattice_periodPair_of_intCast_comp_eq_zero τ hm using 1
  simp only [ModularGroup.denom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Choose a period representative and homothety simultaneously, so the
representative itself scales to 1/n. -/
theorem marked_tau_scale (L : PeriodPair) (T : L.ellipticLatticeModel.toAffine.Point)
    (ht : addOrderOf T = n) (hn : n ≠ 0) :
    ∃ (τ : ℍ) (u : ℂˣ) (t : ℂ), (u • L).lattice = τ.periodPair.lattice ∧
      T = L.weierstrassPoint t ∧ (u : ℂ) * t = 1 / (n : ℂ) := by
  obtain ⟨c, τ, hc⟩ := L.exists_lattice_eq_smul_periodPair
  let f := PeriodPair.pointAddEquivOfLatticeEq hc
  obtain ⟨γ, hγ⟩ := point_as_denom τ (f T) ((f.addOrderOf_eq T).trans ht) hn
  have hT : T = L.weierstrassPoint ((c : ℂ) * (denom γ τ / n)) := by
    apply f.injective
    exact hγ.trans (PeriodPair.pointAddEquivOfLatticeEq_weierstrassPoint hc _).symm
  let δ := Units.mk0 _ (denom_ne_zero γ τ)
  let u := δ⁻¹ * c⁻¹
  have hu : (u • L).lattice = (γ • τ).periodPair.lattice := by
    rw [PeriodPair.lattice_smul_eq_of_lattice_eq u hc, ← mul_smul]
    simp only [u, mul_assoc, inv_mul_cancel, mul_one]
    exact (lattice_periodPair_smul γ τ).symm
  refine ⟨γ • τ, u, _, hu, hT, ?_⟩
  simp only [u, δ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp [c.ne_zero, denom_ne_zero γ τ]

/-- Every point of exact order n admits the standard marking on an
isomorphic complex lattice model. -/
theorem marked_tau (L : PeriodPair) (T : L.ellipticLatticeModel.toAffine.Point)
    (ht : addOrderOf T = n) (hn : n ≠ 0) :
    ∃ τ : ℍ, ∃ e : Isogeny L.ellipticLatticeModel.toAffine τ.periodPair.ellipticLatticeModel.toAffine,
      e.degree = 1 ∧ e.toPointHom T = τ.periodPair.weierstrassPoint (1 / (n : ℂ)) := by
  obtain ⟨τ, u, t, hu, hT, hmul⟩ := marked_tau_scale L T ht hn
  obtain ⟨e, hd, he, _⟩ := period_hom L τ.periodPair u (by
    intro z hz
    rw [← hu]
    exact (mem_scaled _ _ _).mpr ⟨z, hz, rfl⟩)
  refine ⟨τ, e, by rw [hd, hu, AddSubgroup.relIndex_self], ?_⟩
  rw [hT, ← Hom.pointMap_ofIsogeny_eq_toPointHom, he, hmul]

#print axioms marked_tau_scale
#print axioms marked_tau
end PrimeTwists.Hecke
