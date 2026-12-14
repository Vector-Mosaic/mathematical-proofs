/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The lattice recovery argument is adapted from Tau Ceti's
Analysis.SpecialFunctions.Elliptic.LatticeClassification to the
ellipticLatticeModel names in TCUniformization.
-/
import FCConj
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Real uniformization for rational short models

The short model fixes the scale of the period lattice. Complex conjugation
preserves its two invariants, so it preserves the lattice. Conjugating the
absolutely convergent series for ℘ and ℘' then gives compatible logarithms.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Elliptic.Specialize Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical ComplexConjugate WeierstrassCurve

section Recovery
open PeriodPair UpperHalfPlane

variable {L M : PeriodPair}

private theorem homothetic (hj : L.ellipticLatticeModel.j = M.ellipticLatticeModel.j) :
    ∃ c : ℂˣ, M.lattice = (c • L).lattice := by
  obtain ⟨a, τ, ha⟩ := L.exists_lattice_eq_smul_periodPair
  obtain ⟨b, υ, hb⟩ := M.exists_lattice_eq_smul_periodPair
  rw [ellipticLatticeModel_j_eq_of_lattice_eq_smul ha,
    ellipticLatticeModel_j_eq_of_lattice_eq_smul hb,
    ellipticLatticeModel_j_periodPair, ellipticLatticeModel_j_periodPair,
    TauCeti.ModularGroup.j_eq_j_iff] at hj
  obtain ⟨γ, rfl⟩ := hj
  have hτ : τ.periodPair.lattice = (a⁻¹ • L).lattice := by
    rw [lattice_smul_eq_of_lattice_eq a⁻¹ ha, inv_smul_smul]
  refine ⟨b * (Units.mk0 (denom γ τ) (denom_ne_zero γ τ))⁻¹ * a⁻¹, ?_⟩
  rw [hb, lattice_smul_eq_of_lattice_eq b (lattice_periodPair_smul γ τ), ← mul_smul,
    lattice_smul_eq_of_lattice_eq _ hτ, ← mul_smul]

private theorem fourth_root_stable (h : L.g₃ = 0) {c : ℂˣ} (hc : (c : ℂ)^4 = 1) :
    (c • L).lattice = L.lattice := by
  obtain ⟨d, hd⟩ := homothetic ((ellipticLatticeModel_j_periodPair _).trans
    (TauCeti.ModularForm.j_I.trans (ellipticLatticeModel_j_eq_1728_iff.mpr h).symm))
  exact lattice_smul_eq_self_of_lattice_eq_smul hd
    (lattice_smul_eq_self_of_pow_eq_one (ζ := Units.mk0 Complex.I I_ne_zero)
      (by simpa using Complex.isPrimitiveRoot_I) UpperHalfPlane.lattice_I_smul_periodPair_I hc)

private theorem sixth_root_stable (h : L.g₂ = 0) {c : ℂˣ} (hc : (c : ℂ)^6 = 1) :
    (c • L).lattice = L.lattice := by
  obtain ⟨d, hd⟩ := homothetic ((ellipticLatticeModel_j_periodPair _).trans
    (TauCeti.ModularForm.j_ρ.trans (ellipticLatticeModel_j_eq_zero_iff.mpr h).symm))
  have hρ : IsPrimitiveRoot
      ((Units.mk0 (UpperHalfPlane.ρ : ℂ) UpperHalfPlane.ρ.ne_zero : ℂˣ) : ℂ) 3 := by
    have hp : ((UpperHalfPlane.ρ : ℂ) + 1)^2 = (UpperHalfPlane.ρ : ℂ) := by
      linear_combination UpperHalfPlane.ρ_sq
    simpa only [Units.val_mk0, hp] using
      UpperHalfPlane.isPrimitiveRoot_ρ_add_one.pow_of_dvd (p := 2) (by norm_num) (by norm_num)
  have hstable (u : ℂˣ) (hu : (u : ℂ)^3 = 1) :
      (u • UpperHalfPlane.ρ.periodPair).lattice = UpperHalfPlane.ρ.periodPair.lattice :=
    lattice_smul_eq_self_of_pow_eq_one hρ UpperHalfPlane.lattice_ρ_smul_periodPair_ρ hu
  refine lattice_smul_eq_self_of_lattice_eq_smul hd ?_
  rcases mul_self_eq_one_iff.mp (by linear_combination hc : (c : ℂ)^3 * (c : ℂ)^3 = 1)
    with he | he
  · exact hstable c he
  · have hc' : c = -1 * -c := by simp
    rw [hc', mul_smul, lattice_neg_one_smul]
    exact hstable (-c) (by rw [Units.val_neg, neg_pow, he]; norm_num)

private theorem recover_lattice (ha : L.g₂ = M.g₂) (hb : L.g₃ = M.g₃) :
    L.lattice = M.lattice := by
  obtain ⟨c, hc⟩ := homothetic (L := L) (M := M) (by
    rw [ellipticLatticeModel_j, ellipticLatticeModel_j, ha, hb])
  obtain ⟨h₂, h₃⟩ := g₂_eq_and_g₃_eq_of_lattice_eq hc
  rw [g₂_smul, ← ha, eq_div_iff (pow_ne_zero 4 c.ne_zero)] at h₂
  rw [g₃_smul, ← hb, eq_div_iff (pow_ne_zero 6 c.ne_zero)] at h₃
  rw [hc]
  symm
  rcases eq_or_ne L.g₃ 0 with h | h
  · have hn : L.g₂ ≠ 0 := fun he => L.ellipticLatticeModel_Δ_ne_zero (by
      rw [ellipticLatticeModel_Δ, he, h]; ring)
    exact fourth_root_stable h ((mul_eq_left₀ hn).mp h₂)
  rcases eq_or_ne L.g₂ 0 with h' | h'
  · exact sixth_root_stable h' ((mul_eq_left₀ h).mp h₃)
  have h4 := (mul_eq_left₀ h').mp h₂
  have h6 := (mul_eq_left₀ h).mp h₃
  exact lattice_smul_eq_self_of_sq_eq_one (by linear_combination h6 - (c : ℂ)^2 * h4)

private theorem short_model (W : WeierstrassCurve ℂ) [W.IsElliptic] [W.IsShortNF] :
    ∃ L : PeriodPair, L.ellipticLatticeModel = W := by
  obtain ⟨τ, hτ⟩ := TauCeti.ModularForm.j_surjective W.j
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq τ.periodPair.ellipticLatticeModel W
    (τ.ellipticLatticeModel_j_periodPair.trans hτ)
  have : (C • τ.periodPair.ellipticLatticeModel).IsShortNF := hC ▸ inferInstance
  have he := C.eq_mk_u_of_isShortNF τ.periodPair.ellipticLatticeModel
    (.of_ne_zero two_ne_zero) (.of_ne_zero three_ne_zero)
  refine ⟨C.u • τ.periodPair, ?_⟩
  rw [ellipticLatticeModel_smul, ← he, hC]

end Recovery

private def conjugatePair (L : PeriodPair) : PeriodPair where
  ω₁ := conj L.ω₁
  ω₂ := conj L.ω₂
  indep := by
    have h := L.indep.map' conjCLE.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr conjCLE.injective)
    convert h using 1
    funext i
    fin_cases i <;> rfl

private theorem conj_mem (L : PeriodPair) (x : ℂ) :
    x ∈ L.lattice ↔ conj x ∈ (conjugatePair L).lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  simp only [conjugatePair]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by simpa using congrArg (conj : ℂ →+* ℂ) h⟩

private def conjEquiv (L M : PeriodPair) (h : ∀ z : ℂ, z ∈ L.lattice ↔ conj z ∈ M.lattice) :
    L.lattice ≃ M.lattice where
  toFun x := ⟨conj x.val, (h _).mp x.property⟩
  invFun x := ⟨conj x.val, (h _).mpr (by rw [conj_conj]; exact x.property)⟩
  left_inv x := Subtype.ext (conj_conj x.val)
  right_inv x := Subtype.ext (conj_conj x.val)

private theorem conjugate_G (L : PeriodPair) (j : ℕ) :
    conj (L.G j) = (conjugatePair L).G j := by
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum]
  simp only [map_inv₀, map_pow]
  exact (conjEquiv L _ (conj_mem L)).tsum_eq (fun z => ((z : ℂ)^j)⁻¹)

theorem real_lattice (E : ShortCurve) :
    ∃ L : PeriodPair, L.ellipticLatticeModel = E.model⁄ℂ ∧
      (∀ z ∈ L.lattice, conj z ∈ L.lattice) := by
  obtain ⟨L, hL⟩ := short_model (E.model⁄ℂ)
  have ha : -(L.g₂ / 4) = (E.a : ℂ) := by
    rw [← PeriodPair.ellipticLatticeModel_a₄, hL]
    rfl
  have hb : -(L.g₃ / 4) = (E.b : ℂ) := by
    rw [← PeriodPair.ellipticLatticeModel_a₆, hL]
    rfl
  have h₂ : L.g₂ = -4 * (E.a : ℂ) := by linear_combination -4 * ha
  have h₃ : L.g₃ = -4 * (E.b : ℂ) := by linear_combination -4 * hb
  have he : L.lattice = (conjugatePair L).lattice := by
    apply recover_lattice
    · have hg : conj L.g₂ = (conjugatePair L).g₂ := by
        simp only [PeriodPair.g₂, map_mul, map_ofNat, conjugate_G]
      rw [← hg, h₂, map_mul, map_ratCast, map_neg, map_ofNat]
    · have hg : conj L.g₃ = (conjugatePair L).g₃ := by
        simp only [PeriodPair.g₃, map_mul, map_ofNat, conjugate_G]
      rw [← hg, h₃, map_mul, map_ratCast, map_neg, map_ofNat]
  refine ⟨L, hL, fun z hz => ?_⟩
  rw [he]
  exact (conj_mem L _).mp hz

private theorem conjugate_coords (L : PeriodPair)
    (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (conj z) = conj (L.weierstrassP z) ∧
      L.derivWeierstrassP (conj z) / 2 = conj (L.derivWeierstrassP z / 2) := by
  have h (x : ℂ) : x ∈ L.lattice ↔ conj x ∈ L.lattice :=
    ⟨hc x, fun hx => by simpa using hc _ hx⟩
  constructor
  · rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum,
      ← (conjEquiv L L h).tsum_eq]
    simp only [map_sub, map_div₀, map_pow, map_one]
    rfl
  · rw [map_div₀, map_ofNat, PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
      map_neg, Complex.conj_tsum, ← (conjEquiv L L h).tsum_eq]
    simp only [map_ofNat, map_sub, map_div₀, map_pow]
    rfl

private theorem zero_heq {W V : WeierstrassCurve ℂ} (he : W = V) :
    HEq (0 : W.toAffine.Point) (0 : V.toAffine.Point) := by
  subst V
  rfl

private theorem some_heq {W V : WeierstrassCurve ℂ} (he : W = V)
    {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y} {h' : V.toAffine.Nonsingular x' y'}
    (hx : x = x') (hy : y = y') :
    HEq (Point.some x y h) (Point.some x' y' h') := by
  subst V x' y'
  rfl

/-- An elliptic logarithm and its conjugate represent the given algebraic
point and the conjugate under the fixed embedding of the algebraic closure. -/
theorem real_log (E : ShortCurve) (L : PeriodPair) (hL : L.ellipticLatticeModel = E.model⁄ℂ)
    (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (P : Tate.Points E.model) :
    ∃ z : ℂ, HEq (L.weierstrassPoint z) (embed E P) ∧
      HEq (L.weierstrassPoint (conj z)) (embed E (Tate.act E.model cc P)) := by
  rcases P with _ | ⟨x,y,h⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [L.weierstrassPoint_zero]
      exact zero_heq hL
    · rw [map_zero, L.weierstrassPoint_zero]
      exact zero_heq hL
  let f : Tate.K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hxy : L.ellipticLatticeModel.toAffine.Nonsingular (Tate.embedding x) (Tate.embedding y) := by
    rw [hL]
    exact (E.model.toAffine.baseChange_nonsingular f.injective x y).mpr h
  obtain ⟨z,hz⟩ := L.weierstrassPoint_surjective (Point.some _ _ hxy)
  have hn : z ∉ L.lattice := fun hm =>
    Point.some_ne_zero hxy (hz.symm.trans (L.weierstrassPoint_of_mem hm))
  have hn' : conj z ∉ L.lattice := fun hm => hn (by simpa using hc _ hm)
  rw [L.weierstrassPoint_of_notMem hn] at hz
  obtain ⟨hx,hy⟩ := Point.some.inj hz
  refine ⟨z, ?_, ?_⟩
  · rw [L.weierstrassPoint_of_notMem hn]
    exact some_heq hL hx hy
  · rw [L.weierstrassPoint_of_notMem hn']
    obtain ⟨hpx,hpy⟩ := conjugate_coords L hc z
    have hx' : L.weierstrassP (conj z) = Tate.embedding (cc x) := by
      rw [hpx, hx, cc, Tate.conjugation_apply]
    have hy' : L.derivWeierstrassP (conj z) / 2 = Tate.embedding (cc y) := by
      rw [hpy, hy, cc, Tate.conjugation_apply]
    exact some_heq hL hx' hy'

#print axioms real_lattice
#print axioms real_log

end PrimeTwists.ShaProof
