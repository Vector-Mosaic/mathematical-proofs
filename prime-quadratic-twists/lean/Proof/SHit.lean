import SBBase
import SReal

/-!
# Simultaneous Frobenius tests at a prime power

A single normal subgroup fixes the torsion and the second division point
and lies in the identity fibre of the first test. The cocycle identity
then makes that test constant on every right coset. The same conjugator
transports the two tests on the square of Frobenius.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent Filter
open scoped Classical Topology WeierstrassCurve

/-- A conjugate of complex conjugation fixes at most twice the torsion
level, with the extra factor needed only at powers of two. -/
theorem card_fixed_prime_pow (E : ShortCurve) {ℓ : ℕ} [hp : Fact ℓ.Prime]
    (j : ℕ) (g u : GQ)
    (h : ∀ X : Tate.Points E.model, (ℓ ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model (u * cc * u⁻¹) X) :
    Nat.card {X : Tate.Points E.model // (ℓ ^ j : ℕ) • X = 0 ∧
      Tate.act E.model g X = X} ≤ 2 * ℓ ^ j := by
  have he (X : Tate.Points E.model) :
      ((ℓ ^ j : ℕ) • X = 0 ∧ Tate.act E.model cc X = X) ↔
      ((ℓ ^ j : ℕ) • Tate.act E.model u X = 0 ∧
        Tate.act E.model g (Tate.act E.model u X) = Tate.act E.model u X) := by
    rw [← map_nsmul, map_eq_zero_iff _ (Tate.act E.model u).injective]
    apply and_congr_right
    intro ht
    rw [h _ (by rw [← map_nsmul, ht, map_zero]), ← Tate.act_mul, inv_mul_cancel_right,
      Tate.act_mul, (Tate.act E.model u).injective.eq_iff]
  rw [← Nat.card_congr (Equiv.subtypeEquiv (Tate.act E.model u).toEquiv he)]
  by_cases h₂ : ℓ = 2
  · subst ℓ
    exact card_fixed_torsion E.model j
  have hm : Odd (ℓ ^ j) := (hp.out.odd_of_ne_two h₂).pow
  have hb := card_fixed_odd E hm 1
  simp only [Units.val_one, one_zsmul] at hb
  exact hb.trans (by omega)

private theorem test_neighbourhood (E : ShortCurve) {m : ℕ} (hm : 0 < m)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (z : GQ → Tate.Points E.model) (hlc : IsLocallyConstant z)
    (U : Tate.Points E.model) :
    ∃ J : Subgroup GQ, J.Normal ∧ IsOpen (J : Set GQ) ∧ J ≤ H ∧
      ∀ y ∈ J, Quiet E m y ∧ z y = z 1 ∧ Tate.act E.model y U = U := by
  have hf (P : Tate.Points E.model) : ∀ᶠ y in 𝓝 (1 : GQ), Tate.act E.model y P = P :=
    ((IsLocallyConstant.iff_eventually_eq _).mp (Tate.act_locallyConstant E.model P) 1).mono
      fun _ h => h.trans (WeierstrassCurve.Affine.Point.map_id P)
  have : Finite (AddSubgroup.torsionBy (Tate.Points E.model) (m : ℤ)) :=
    (E.model⁄Tate.K).finite_torsionBy (Int.natCast_ne_zero.mpr hm.ne')
  have ht : ∀ᶠ y in 𝓝 (1 : GQ), ∀ X : AddSubgroup.torsionBy (Tate.Points E.model) (m : ℤ),
      Tate.act E.model y X.val = X.val := eventually_all.mpr fun X => hf _
  have hh : ∀ᶠ y in 𝓝 (1 : GQ), y ∈ H := hH.mem_nhds H.one_mem
  have hz : ∀ᶠ y in 𝓝 (1 : GQ), z y = z 1 := (IsLocallyConstant.iff_eventually_eq _).mp hlc 1
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (hh.and (ht.and (hz.and (hf U))))
  obtain ⟨J,hJ⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hv
  refine ⟨J.toSubgroup, J.isNormal', J.isOpen', fun _ hy => (hV (hJ hy)).1, ?_⟩
  intro y hy
  obtain ⟨hY, hZ, hU⟩ := (hV (hJ hy)).2
  refine ⟨?_, hZ, hU⟩
  intro X hX
  exact hY ⟨X, show (m : ℤ) • X = 0 by rw [natCast_zsmul, hX]⟩

private theorem act_mod (E : ShortCurve) (P : Tate.Points E.model)
    {a b : GQ} (h : Tate.act E.model (a⁻¹ * b) P = P) :
    Tate.act E.model b P = Tate.act E.model a P := by
  have he := Tate.act_mul E.model a (a⁻¹ * b) P
  rwa [mul_inv_cancel_left, h] at he

private theorem test_mod {E : ShortCurve} {m : ℕ} {z : GQ → Tate.Points E.model}
    (hz : TestMap E m 1 z) {a b : GQ} (h : z (a⁻¹ * b) = z 1) : z b = z a := by
  calc
    z b = z (a * (a⁻¹ * b)) := by rw [mul_inv_cancel_left]
    _ = z (a * 1) := by rw [hz.cocycle, h, ← hz.cocycle]
    _ = z a := by rw [mul_one]

/-- The two comparisons use a common conjugator. In particular they apply
before taking orders or choosing any numerical bounds on the orders. -/
theorem prime_power_hit (E : ShortCurve) {ℓ : ℕ} [hp : Fact ℓ.Prime]
    (j : ℕ) (χ : GQ →* ℤˣ) (hcc : χ cc = -1)
    (H : Subgroup GQ) [H.Normal] (hH : IsOpen (H : Set GQ)) (hχ : ∀ h : H, χ h = 1)
    (z : GQ → Tate.Points E.model) (hz : TestMap E (ℓ ^ j) 1 z) (hlc : IsLocallyConstant z)
    (U : Tate.Points E.model) (x : GQ) (hx : x ∈ H) (qx : Quiet E (ℓ ^ j) x) (N : ℕ) :
    ∃ q > N, q.Prime ∧ ¬ q ∣ ℓ ^ j ∧ Inert E χ (ℓ ^ j) q ∧
      ∃ u : GQ, (u * cc * u⁻¹)⁻¹ * frob q ∈ H ∧
        z (frob q * frob q) = z (u * (cc * x * (cc * x)) * u⁻¹) ∧
        Tate.act E.model (frob q * frob q) U =
          Tate.act E.model (u * (cc * x * (cc * x)) * u⁻¹) U := by
  let g := cc * x
  have hm : 0 < ℓ ^ j := pow_pos hp.out.pos j
  obtain ⟨J, hJ, hj, hle, hf⟩ := test_neighbourhood E hm H hH z hlc U
  have hc : ChebotarevClass fun q => ∃ u : GQ, (u * g * u⁻¹)⁻¹ * frob q ∈ J := by
    obtain ⟨F, a, h⟩ := exists_frobenius_class J hJ hj g
    exact ⟨F, a, ∅, fun q _ hq _ => h q hq⟩
  obtain ⟨q, hq, ⟨u, hy⟩, hn⟩ := Kummer.exists_prime_of_proportion
    (hc.proportion.erase (Finset.range (max N ℓ + 1)))
  rw [Finset.mem_range] at hn
  have hnd : ¬ q ∣ ℓ ^ j := by
    intro hd
    have := Nat.le_of_dvd hp.out.pos (hq.dvd_of_dvd_pow hd)
    omega
  have hcoset : (u * cc * u⁻¹)⁻¹ * frob q ∈ H := by
    have hg : cc⁻¹ * g ∈ H := by rwa [show cc⁻¹ * g = x from inv_mul_cancel_left cc x]
    have h := H.mul_mem ((inferInstance : H.Normal).conj_mem _ hg u) (hle hy)
    convert h using 1
    group
  have hsign : χ (frob q) = -1 := by
    have he := hχ ⟨_, hcoset⟩
    change χ ((u * cc * u⁻¹)⁻¹ * frob q) = 1 at he
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    rw [← he, map_mul, map_mul, map_inv, mul_comm (χ u), mul_assoc, mul_inv_cancel, mul_one, hcc]
  have he (X : Tate.Points E.model) (hX : (ℓ ^ j : ℕ) • X = 0) :
      Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X := by
    refine (act_mod E X ((hf _ hy).1 X hX)).trans ?_
    unfold g
    rw [mul_assoc u (cc * x), Tate.act_mul, Tate.act_mul, Tate.act_mul,
      qx _ (by rw [← map_nsmul, hX, map_zero]), ← Tate.act_mul, ← Tate.act_mul, mul_assoc]
  have hsq : (u * (g * g) * u⁻¹)⁻¹ * (frob q * frob q) ∈ J := by
    have h := J.mul_mem (hJ.conj_mem' _ hy (u * g * u⁻¹)) hy
    convert h using 1
    group
  exact ⟨q, by omega, hq, hnd, ⟨hsign, ⟨u, he⟩, card_fixed_prime_pow E j _ u he⟩,
    u, hcoset, test_mod hz (hf _ hsq).2.1, act_mod E U (hf _ hsq).2.2⟩

/-- A locally constant test and the displacement of one division point
are both detected at arbitrarily large inert primes. Their losses can differ. -/
theorem second_primes (E : ShortCurve) {ℓ : ℕ} [Fact ℓ.Prime]
    (j : ℕ) (χ : GQ →* ℤˣ) (hcc : χ cc = -1)
    (H : Subgroup GQ) [H.Normal] (hH : IsOpen (H : Set GQ)) (hχ : ∀ h : H, χ h = 1)
    (z : GQ → Tate.Points E.model) (hz : TestMap E (ℓ ^ j) 1 z) (hlc : IsLocallyConstant z)
    (A U : Tate.Points E.model) (hU : (ℓ ^ j : ℕ) • U = A)
    (x : GQ) (hx : x ∈ H) (qx : Quiet E (ℓ ^ j) x)
    (ha : ∀ u : GQ, Tate.act E.model (u * (cc * x * (cc * x)) * u⁻¹) A = A ∧
      addOrderOf (Tate.act E.model (u * (cc * x * (cc * x)) * u⁻¹) U - U) =
        addOrderOf (Tate.act E.model (cc * x * (cc * x)) U - U))
    {C D : ℕ} (hr : ℓ ^ j ∣ C * addOrderOf (z (cc * x * (cc * x))))
    (hu : ℓ ^ j ∣ D * addOrderOf (Tate.act E.model (cc * x * (cc * x)) U - U)) (N : ℕ) :
    ∃ q > N, q.Prime ∧ ¬ q ∣ ℓ ^ j ∧ Inert E χ (ℓ ^ j) q ∧
      Tate.act E.model (frob q * frob q) A = A ∧
      (ℓ ^ j ∣ C * addOrderOf (z (frob q * frob q))) ∧
      (ℓ ^ j ∣ D * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  obtain ⟨q, hq, hp, hd, hi, u, -, he, hf⟩ :=
    prime_power_hit E j χ hcc H hH hχ z hz hlc U x hx qx N
  refine ⟨q, hq, hp, hd, hi, ?_, ?_, ?_⟩
  · have h := congrArg (fun X => (ℓ ^ j : ℕ) • X) hf
    simp only [← map_nsmul, hU, (ha u).1] at h
    exact h
  · rwa [he, hz.conjugate_order qx.ccsq rfl u]
  · rwa [hf, (ha u).2]

#print axioms card_fixed_prime_pow
#print axioms prime_power_hit
#print axioms second_primes

end PrimeTwists.ShaProof
