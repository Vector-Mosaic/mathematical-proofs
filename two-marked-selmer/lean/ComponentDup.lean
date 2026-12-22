import ComponentValuation
import RepulsionHeight

/-! # Smooth reduction and primitive duplication

A common zero of the homogeneous duplication polynomials at a finite
abscissa would annul both partial derivatives of the cubic.
-/

open WeierstrassCurve ValuativeRel IsLocalRing
open scoped Classical

noncomputable section

namespace TwoMarked.Component
open Repulsion

/-- Rational points in the completion, preserving the group law. -/
def localize (p : ℕ) [Fact p.Prime] (A B : ℤ) :
    Points A B →+ (model p A B).toAffine.Point :=
  Affine.Point.baseChange ℚ ℚ_[p] (W' := (curve A B).toAffine)

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "V" => valuation K
local notation "O" => Valuation.valuationSubring (valuation ℚ_[p])
local notation "k" => ResidueField O

theorem cast_residue_zero (x : ℤ) : (x : k) = 0 ↔ (p : ℤ) ∣ x := by
  have hp : Irreducible (p : O) := TauCeti.Padic.irreducible_natCast_self p
  rw [← map_intCast (residue O), residue_eq_zero_iff, hp.maximalIdeal_eq,
    Ideal.mem_span_singleton]
  simpa using (p_pow_dvd_intCast (p := p) 1 x)

private theorem localized {A B : ℤ} {x y : ℚ} (h : (curve A B).toAffine.Nonsingular x y) :
    ∃ h' : (model p A B).toAffine.Nonsingular (x : K) (y : K),
      localize p A B (Affine.Point.some x y h) = Affine.Point.some (x : K) (y : K) h' := by
  have h' : (model p A B).toAffine.Nonsingular (x : K) (y : K) :=
    ((curve A B).toAffine.map_nonsingular (algebraMap ℚ K).injective x y).mpr h
  exact ⟨h', rfl⟩

private theorem reduction_iff {A B : ℤ} {x y : K}
    (h : (model p A B).toAffine.Nonsingular x y) {X Y : O} (hx : (X : K) = x)
    (hy : (Y : K) = y) :
    Affine.Point.some x y h ∈ smooth p A B ↔
      (short (A : k) (B : k)).toAffine.Nonsingular (residue O X) (residue O Y) := by
  subst x y
  unfold smooth
  rw [Affine.some_mem_nonsingularReduction_iff V h
      (((valuation K).mem_valuationSubring_iff _).mp X.property)]
  have he : (integralModel O (model p A B)).map (residue O) = short (A : k) (B : k) := by
    rw [integralModel_eq_of_baseChange_eq (model_baseChange p A B)]
    simp [short, WeierstrassCurve.map]
  change ((integralModel O (model p A B)).map (residue O)).toAffine.Nonsingular
      (residue O X) (residue O Y) ↔ _
  rw [he]

variable (p) in
/-- Integral affine points with unit x avoid the unique singularity of the
special cubic when both coefficients vanish at the place. -/
theorem smooth_of_unit {A B x y : ℤ} (hp : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)
    (hx : ¬ (p : ℤ) ∣ x) (h : (curve A B).toAffine.Nonsingular x y) :
    localize p A B (.some x y h) ∈ smooth p A B := by
  obtain ⟨h', he⟩ := localized (p := p) h
  rw [he, reduction_iff h' (X := (x : O)) (Y := (y : O)) (by simp) (by simp),
    map_intCast, map_intCast]
  have ha : (A : k) = 0 := (cast_residue_zero _).mpr ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans hp.1)
  have hb : (B : k) = 0 := (cast_residue_zero _).mpr ((dvd_pow_self _ (by decide : 6 ≠ 0)).trans hp.2)
  apply Affine.nonsingular_of_isSingular_zero
  · simp [Affine.isSingular_zero, short, ha, hb]
  · have hi : y^2 = x^3 + A*x + B := by
      have hh := h.left
      simp [Affine.equation_iff,curve,short] at hh
      exact_mod_cast hh
    have hj := congrArg (Int.castRingHom k) hi
    simpa [Affine.equation_iff,short] using hj
  · exact mt (cast_residue_zero _).mp hx

private theorem dup_nonzero {F : Type*} [Field F] {A B x y u v : F}
    (h : (short A B).toAffine.Nonsingular x y) (hx : u = v*x) (hv : v ≠ 0)
    (hn : num A B u v = 0) (hd : den A B u v = 0) : False := by
  have he : y^2 = x^3 + A*x+B := by
    simpa [Affine.equation_iff, short] using h.left
  have h₁ : den A B u v = (2 * y)^2 * v^4 := by
    unfold den
    rw [hx, mul_pow 2 y, he]
    ring
  have h₂ : num A B u v + 2*x*den A B u v = (3*x^2 + A)^2 * v^4 := by
    unfold num den
    rw [hx]
    ring
  have h₃ : 2 * y = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (h₁.symm.trans hd)).resolve_right (pow_ne_zero _ hv))
  have h₄ : 3*x^2 + A = 0 := by
    rw [hn, hd, mul_zero, add_zero] at h₂
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h₂.symm).resolve_right (pow_ne_zero _ hv))
  simp [Affine.nonsingular_iff',short,h₃,h₄] at h


private theorem int_val_le_one (a : ℤ) : V (a : K) ≤ 1 := by
  have ha := ((valuation K).mem_valuationSubring_iff _).mp (a : O).property
  simpa using ha

private theorem int_val_eq_one {a : ℤ} (ha : (a : k) ≠ 0) : V (a : K) = 1 := by
  have hm : residue O (a : O) ≠ 0 := by simpa using ha
  rw [Ne, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, not_lt] at hm
  exact (int_val_le_one a).antisymm (by simpa using hm)

/-- The local criterion for the two homogeneous quartics to stay primitive. -/
theorem not_common_prime {A B u v : ℤ} {P : Points A B} (h : Repulsion.Rep P u v)
    (hc : IsCoprime u v) (hm : localize p A B P ∈ smooth p A B)
    (hn : (p : ℤ) ∣ num A B u v) (hd : (p : ℤ) ∣ den A B u v) : False := by
  have hn' : num (A : k) (B : k) (u : k) (v : k) = 0 := by
    simpa [num] using (cast_residue_zero (p := p) _).mpr hn
  have hd' : den (A : k) (B : k) (u : k) (v : k) = 0 := by
    simpa [den] using (cast_residue_zero (p := p) _).mpr hd
  have hv : (v : k) ≠ 0 := by
    intro h₀
    have hu : (u : k) = 0 := by simpa [num,h₀] using hn'
    have hc' : IsCoprime (u : k) (v : k) := hc.intCast
    rw [hu, h₀] at hc'
    exact not_isCoprime_zero_zero hc'
  cases P with
  | zero =>
    simp [Repulsion.Rep,Affine.Point.xRep] at h
    have hv' : v = 0 := by exact_mod_cast h.symm
    exact hv (by simp [hv'])
  | some x y hP =>
    simp [Repulsion.Rep] at h
    have hux : (u : K) = (v : K)*(x : K) := by
      simpa using congrArg (algebraMap ℚ K) h
    have hx : V (x : K) ≤ 1 := by
      have hu := int_val_le_one (p := p) u
      rwa [hux, map_mul, int_val_eq_one hv, one_mul] at hu
    obtain ⟨h', he⟩ := localized (p := p) hP
    let X : O := ⟨_, ((valuation K).mem_valuationSubring_iff _).mpr hx⟩
    let Y : O := ⟨_, ((valuation K).mem_valuationSubring_iff _).mpr
      (Affine.valuation_y_le_one_of_valuation_x_le_one V h'.left hx)⟩
    rw [he, reduction_iff h' (X := X) (Y := Y) rfl rfl] at hm
    have hux' : (u : O) = (v : O) * X := by
      apply IsFractionRing.injective O K
      rw [map_intCast, map_mul, map_intCast]
      exact hux
    have hr : (u : k) = (v : k) * residue O X := by
      simpa using congrArg (residue O) hux'
    exact dup_nonzero hm hr hv hn' hd'

/-- Smoothness on the original equation at every prime precludes all finite-place
cancellation in the next homogeneous duplication. This includes the prime 2. -/
theorem primitive_double {A B u v : ℤ} {P : Points A B} (h : Repulsion.Rep P u v)
    (hc : IsCoprime u v) (hm : ∀ (p : ℕ) [Fact p.Prime], localize p A B P ∈ smooth p A B) :
    IsCoprime (num A B u v) (den A B u v) := by
  rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
  apply not_common_prime h hc (hm q)
  · rw [← Int.natAbs_dvd_natAbs]; simpa using h₁
  · rw [← Int.natAbs_dvd_natAbs]; simpa using h₂

end TwoMarked.Component
