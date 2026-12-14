module

public import PrimeTwists.Chebotarev
public import PrimeTwists.Quadratic
public import PrimeTwists.Silverman
public import PrimeTwists.Tate

@[expose] public section

/-!
# Matching the action on finitely many geometric points

Chebotarev supplies a prime outside a finite set and a single conjugate
of its arithmetic Frobenius in a prescribed neighbourhood of an absolute
Galois element. Two quadratic character values can be retained at the
original Frobenius, since they are unchanged by conjugation.
-/

namespace PrimeTwists.CMFrobenius

open Filter
open scoped Topology

private theorem match_neighbourhood (S : Finset ℕ) (g : GQ) {U : Set GQ} (hU : U ∈ 𝓝 g) :
    ∃ (p : ℕ) (h : GQ), p.Prime ∧ p ∉ S ∧ h * frob p * h⁻¹ ∈ U := by
  obtain ⟨V, hV, ho, hg⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen ((fun y : GQ => g * y) ⁻¹' V) :=
    ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hopen (by simpa using hg)
  obtain ⟨F, σ, hσ⟩ := exists_frobenius_class N.toSubgroup N.isNormal' N.isOpen' g
  let : NumberField F := ⟨⟩
  obtain ⟨p, hp, hclass, hS⟩ :=
    Kummer.exists_prime_of_proportion ((primeProportion_frobenius σ).erase S)
  obtain ⟨u, hu⟩ := hσ p hclass
  have hy : g⁻¹ * (u⁻¹ * frob p * u) ∈ N.toSubgroup := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      N.isNormal'.conj_mem' _ hu u
  have hv : g * (g⁻¹ * (u⁻¹ * frob p * u)) ∈ V := hN hy
  refine ⟨p, u⁻¹, hp, hS, hV ?_⟩
  rwa [inv_inv, ← mul_inv_cancel_left g (u⁻¹ * frob p * u)]

/-- One prime and one conjugation realize the requested action simultaneously
on all the points, with the two quadratic characters fixed. -/
theorem match_finite {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)
    (B : ShortCurve) {J : Type} [Fintype J] (f : J → Tate.Points B.model)
    (S : Finset ℕ) (g : GQ) :
    ∃ (p : ℕ) (h : GQ), p.Prime ∧ p ∉ S ∧ qD.χ (frob p) = qD.χ g ∧
      qd.χ (frob p) = qd.χ g ∧
      ∀ i, Tate.act B.model (h * frob p * h⁻¹) (f i) = Tate.act B.model g (f i) := by
  have hD : ∀ᶠ x in 𝓝 g, qD.χ x = qD.χ g :=
    ((isOpen_discrete ({qD.χ g} : Set ℤˣ)).preimage qD.continuous).mem_nhds (x := g) rfl
  have hd : ∀ᶠ x in 𝓝 g, qd.χ x = qd.χ g :=
    ((isOpen_discrete ({qd.χ g} : Set ℤˣ)).preimage qd.continuous).mem_nhds (x := g) rfl
  have hf : ∀ᶠ x in 𝓝 g, ∀ i, Tate.act B.model x (f i) = Tate.act B.model g (f i) :=
    eventually_all.mpr fun i =>
      (IsLocallyConstant.iff_eventually_eq _).mp (Tate.act_locallyConstant B.model (f i)) g
  obtain ⟨p, h, hp, hS, hD', hd', hf'⟩ := match_neighbourhood S g (hD.and (hd.and hf))
  refine ⟨p, h, hp, hS, ?_, ?_, hf'⟩
  · rwa [map_mul, map_mul, map_inv, mul_comm (qD.χ h), mul_inv_cancel_right] at hD'
  · rwa [map_mul, map_mul, map_inv, mul_comm (qd.χ h), mul_inv_cancel_right] at hd'

#print axioms match_finite
end PrimeTwists.CMFrobenius
