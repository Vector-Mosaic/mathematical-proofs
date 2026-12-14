module

public import PrimeTwists.Rows
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Subspace
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

@[expose] public section

/-!
# The Eisenstein part of the weight-two coefficient expansion

The prime-power identity for a twisted divisor sum gives the two-term Hecke
recurrence, including at indices already divisible by the prime. All translates
by divisors of the level preserve that recurrence. The two summands of the
corrected weight-two series have the same trace.
-/

namespace PrimeTwists

namespace EisensteinRows

noncomputable section

variable {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- Local coefficients with Euler parameters x and y. -/
private def geometric (x y : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), x ^ (k - j) * y ^ j

private theorem geometric_succ (x y : ℂ) (k : ℕ) :
    geometric x y (k + 1) = x * geometric x y k + y ^ (k + 1) := by
  unfold geometric
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', mul_assoc]

private theorem geometric_two (x y : ℂ) (k : ℕ) :
    geometric x y (k + 2) =
      (x + y) * geometric x y (k + 1) - x * y * geometric x y k := by
  rw [geometric_succ x y (k + 1), geometric_succ x y k, pow_succ y (k + 1)]
  ring

/-- A local Euler factor of degree two gives the recurrence at every positive
index, regardless of the valuations at primes dividing the level. -/
private theorem recurrence {A : ArithmeticFunction ℂ} (hA : A.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) (x y : ℂ) (hpow : ∀ k : ℕ, A (p ^ k) = geometric x y k)
    (n : ℕ) (hn : n ≠ 0) :
    A (p * n) = (x + y) * A n - if p ∣ n then x * y * A (n / p) else 0 := by
  obtain ⟨e, m, hnd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hnd
  have hmul (k : ℕ) : A (p ^ k * m) = geometric x y k * A m := by
    rw [hA.map_mul_of_coprime (hc.pow_left _), hpow]
  have hstep (k : ℕ) : p * (p ^ k * m) = p ^ (k + 1) * m := by
    rw [pow_succ', mul_assoc]
  cases e with
  | zero =>
    rw [hstep, hmul, hmul]
    simp [geometric, Finset.sum_range_succ, hnd]
  | succ e =>
    have hd : p ∣ p ^ (e + 1) * m := by rw [← hstep]; exact dvd_mul_right _ _
    have hdiv : p ^ (e + 1) * m / p = p ^ e * m := by
      rw [← hstep, Nat.mul_div_cancel_left _ hp.pos]
    rw [ite_eq_left hd, hdiv, hstep, hmul, hmul, hmul, geometric_two]
    ring

private def raiseBy (a : ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if a ∣ n then F (n / a) else 0

private theorem raiseBy_mul {a : ℕ} (ha : 0 < a) (F : ℕ → ℂ) (m : ℕ) :
    raiseBy a F (a * m) = F m := by
  rw [raiseBy, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ ha]

/-- Translation `z ↦ a z` commutes with the recurrence at p when p is
coprime to the full level and a divides that level. -/
private theorem raised [NeZero N] {a : ℕ} (ha : a ∣ N) {F t : ℕ → ℂ}
    (h : IsHeckeRow χ F t) : IsHeckeRow χ (raiseBy a F) t := by
  intro p hp hc n hn
  have hpa := hc.of_dvd_right ha
  have hapos := Nat.pos_of_dvd_of_pos ha (NeZero.pos N)
  by_cases had : a ∣ n
  · obtain ⟨m, rfl⟩ := had
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    rw [mul_left_comm p a m, raiseBy_mul hapos, raiseBy_mul hapos, h p hp hc m hm]
    by_cases hpm : p ∣ m
    · rw [ite_eq_left hpm, ite_eq_left (hpa.dvd_mul_left.mpr hpm), Nat.mul_div_assoc _ hpm,
        raiseBy_mul hapos]
    · rw [ite_eq_right hpm, ite_eq_right (mt hpa.dvd_mul_left.mp hpm)]
  · have hapn : ¬a ∣ p * n := mt hpa.symm.dvd_mul_left.mp had
    rw [raiseBy, ite_eq_right hapn, raiseBy, ite_eq_right had, mul_zero]
    split
    next hpn =>
      have hdiv : ¬a ∣ n / p := fun hdiv => had (hdiv.trans (Nat.div_dvd_of_dvd hpn))
      rw [raiseBy, ite_eq_right hdiv, mul_zero, sub_zero]
    next => rw [sub_zero]

private theorem combine {F G t : ℕ → ℂ} (h : IsHeckeRow χ F t) (k : IsHeckeRow χ G t)
    (a b : ℂ) : IsHeckeRow χ (fun n => a * F n + b * G n) t := by
  intro p hp hc n hn
  dsimp only
  rw [h p hp hc n hn, k p hp hc n hn]
  split <;> ring

private theorem scale {F t : ℕ → ℂ} (h : IsHeckeRow χ F t) (a : ℂ) :
    IsHeckeRow χ (fun n => a * F n) t := by
  intro p hp hc n hn
  dsimp only
  rw [h p hp hc n hn]
  split <;> ring

private theorem congr_pos {F G t : ℕ → ℂ} (h : IsHeckeRow χ F t)
    (he : ∀ n, n ≠ 0 → G n = F n) : IsHeckeRow χ G t := by
  intro p hp hc n hn
  rw [he _ (mul_ne_zero hp.ne_zero hn), he n hn, h p hp hc n hn]
  by_cases hpn : p ∣ n
  · have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp.pos
    rw [he _ hpos.ne']
  · rw [ite_eq_right hpn, ite_eq_right hpn]

private def parameters {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (n : ℕ) : ℂ := ψ n + (n : ℂ) * φ n

private theorem divisor_row {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hu : u ∣ N) (hv : v ∣ N)
    (hχ : (ψ.changeLevel hu * φ.changeLevel hv).toUnitHom = χ) :
    IsHeckeRow χ (DirichletCharacter.twistedDivisorSum 1 ψ φ) (parameters ψ φ) ∧
      IsEisensteinTrace χ (parameters ψ φ) := by
  constructor
  · intro p hp hc n hn
    have hpow (k : ℕ) : DirichletCharacter.twistedDivisorSum 1 ψ φ (p ^ k) =
        geometric (ψ p) ((p : ℂ) * φ p) k := by
      rw [DirichletCharacter.twistedDivisorSum_apply_prime_pow _ _ _ _ hp, geometric]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_one, mul_pow]
      ring
    have hvalue : (χ (ZMod.unitOfCoprime p hc) : ℂ) = ψ p * φ p := by
      rw [← hχ, MulChar.coe_toUnitHom, MulChar.mul_apply, ZMod.coe_unitOfCoprime,
        DirichletCharacter.changeLevel_natCast_of_coprime hu ψ hc,
        DirichletCharacter.changeLevel_natCast_of_coprime hv φ hc]
    rw [parameters, hvalue, mul_left_comm (p : ℂ) (ψ p) (φ p)]
    exact recurrence (DirichletCharacter.isMultiplicative_twistedDivisorSum 1 ψ φ)
      hp (ψ p) ((p : ℂ) * φ p) hpow n hn
  · refine ⟨(ψ.changeLevel hu).toUnitHom, (φ.changeLevel hv).toUnitHom, ?_, ?_⟩
    · rw [← hχ]
      ext x
      rw [MonoidHom.mul_apply, Units.val_mul, MulChar.coe_toUnitHom, MulChar.coe_toUnitHom,
        MulChar.coe_toUnitHom, MulChar.mul_apply]
    · intro p _ hc
      rw [parameters, MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime,
        DirichletCharacter.changeLevel_natCast_of_coprime hu ψ hc,
        DirichletCharacter.changeLevel_natCast_of_coprime hv φ hc]

/-- Carry the scalar of each summand inside its row. Only the finite support
of the linear combination is enumerated. -/
private theorem assemble {ι V : Type*} [AddCommMonoid V] [Module ℂ V]
    (Q : ℕ → V →ₗ[ℂ] ℂ) (f : ι → V) (t : ι → ℕ → ℂ)
    (h : ∀ i, IsHeckeRow χ (fun n => Q n (f i)) (t i) ∧ IsEisensteinTrace χ (t i))
    (c : ι →₀ ℂ) :
    ∃ r : ℕ, ∃ F T : Fin r → ℕ → ℂ,
      (∀ i, IsHeckeRow χ (F i) (T i) ∧ IsEisensteinTrace χ (T i)) ∧
      ∀ n : ℕ, Q n (c.sum fun i a => a • f i) = ∑ i, F i n := by
  classical
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨Fintype.card ↥c.support, fun j n => c (e j) * Q n (f (e j)), fun j => t (e j),
    fun j => ⟨scale (h (e j)).1 _, (h (e j)).2⟩, ?_⟩
  intro n
  rw [Finsupp.sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact ((e.sum_comp (fun i : ↥c.support => c i * Q n (f i))).trans
    (Finset.sum_coe_sort c.support (fun i => c i * Q n (f i)))).symm

open UpperHalfPlane TauCeti TauCeti.EisensteinSeries


/-- The corrected series has coefficients `-24 σ₁(n) + 24 t σ₁(n/t)`, with
the second summand supported on multiples of `t`. Both rows have the same
trace, including when the correction cancels the entire series at `t = 1`. -/
private theorem weightTwo_row [NeZero N] (a : CharIndex N 2) (hχ : a.nebentypus = χ) :
    IsHeckeRow χ (fun n => (qExpansion 1 a.weightTwoForm).coeff n) (parameters a.psi a.phi) ∧
      IsEisensteinTrace χ (parameters a.psi a.phi) := by
  have hd := divisor_row a.psi a.phi a.u_dvd a.v_dvd (a.nebentypus_def.symm.trans hχ)
  have ht := raised a.t_dvd hd.1
  refine ⟨?_, hd.2⟩
  by_cases h : a.psi = 1 ∧ a.phi = 1
  · refine congr_pos (combine hd.1 ht (-24) (24 * (a.t : ℂ))) ?_
    intro n hn
    dsimp only [raiseBy]
    rw [a.qExpansion_weightTwoForm_coeff_of_eq_one h hn, a.twistedDivisorSum_of_eq_one h 1 n,
      a.twistedDivisorSum_of_eq_one h 1 (n / a.t)]
    split_ifs <;> ring
  · refine congr_pos ht ?_
    intro n hn
    exact a.qExpansion_weightTwoForm_coeff_of_ne_one (not_and_or.mp h) hn

private def coefficient (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) :
    modFormCharSpace 2 χ →ₗ[ℂ] ℂ :=
  ((PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos
    (one_mem_strictPeriods_Gamma1_map N) 2)).comp (modFormCharSpace 2 χ).subtype

private theorem coefficient_apply (W : modFormCharSpace 2 χ) (n : ℕ) :
    coefficient χ n W = (qExpansion 1 W.val).coeff n := by
  simp only [coefficient, LinearMap.comp_apply, Submodule.subtype_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply]

end

end EisensteinRows

open UpperHalfPlane TauCeti TauCeti.EisensteinSeries
open EisensteinRows

/-- Every element of the fixed-character weight-two Eisenstein subspace has
a finite row expansion. The equality holds at every positive index. Only the
prime giving the recurrence is assumed to be coprime to the level. -/
theorem eisenstein_rows {N : ℕ} [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (W : TauCeti.modFormCharSpace 2 χ) (hW : W ∈ TauCeti.weightTwoEisensteinSubspace χ) :
    ∃ r : ℕ, ∃ F t : Fin r → ℕ → ℂ,
      (∀ i, IsHeckeRow χ (F i) (t i) ∧ IsEisensteinTrace χ (t i)) ∧
      ∀ n : ℕ, n ≠ 0 → (qExpansion 1 W.val).coeff n = ∑ i, F i n := by
  classical
  let I := {a : CharIndex N 2 // a.nebentypus = χ}
  let f (i : I) : modFormCharSpace 2 χ := i.val.weightTwoInCharSpace i.property
  let t (i : I) := parameters i.val.psi i.val.phi
  have hr (i : I) :
      IsHeckeRow χ (fun n => coefficient χ n (f i)) (t i) ∧ IsEisensteinTrace χ (t i) := by
    simpa only [coefficient_apply, f, t, CharIndex.coe_weightTwoInCharSpace] using
      weightTwo_row i.val i.property
  obtain ⟨c, rfl⟩ := (mem_weightTwoEisensteinSubspace_iff χ W).mp hW
  obtain ⟨r, F, T, hrows, he⟩ := assemble (coefficient χ) f t hr c
  refine ⟨r, F, T, hrows, ?_⟩
  intro n _
  rw [← coefficient_apply]
  exact he n

#print axioms eisenstein_rows

end PrimeTwists
