import ECGeometry

/-!
# An inert CM field with a cyclic quotient at the full level

Choose a negative prime discriminant congruent to one modulo 8n and a
quadratic nonresidue modulo p. The first congruence gives the integral
generator a root zero modulo n, even at the dyadic part of the level.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical Orientations
open scoped Classical NumberField

private theorem packet_of_congruent {n : ℕ} {F : Domain}
    (h : NumberField.discr F.K ≡ 1 [ZMOD (8*n : ℕ)]) : Nonempty (Packet n F) := by
  have hc : (F.c : ZMod n) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp h
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at ha
    refine ⟨2 * a, ?_⟩
    rw [Domain.c, ha, show (n : ℤ) * (2 * a) = 2 * ((n : ℤ) * a) by ring]
    omega
  have hm : (0 : ZMod n) * 0 = (-F.c) • (1 : ZMod n) + (1 : ℤ) • (0 : ZMod n) := by
    simp [zsmul_eq_mul, hc]
  let f : CMOrder F.c →ₐ[ℤ] ZMod n := QuadraticAlgebra.lift ⟨0, hm⟩
  exact ⟨f.comp F.order.toAlgHom, 1⟩

theorem inert_packet {n p : ℕ} [Fact p.Prime] (hn : n ≠ 0) (hc : p.Coprime n)
    (hp : 3 < p) :
    ∃ F : Domain, SplitField n F ∧ legendreSym p (NumberField.discr F.K) = -1 ∧
      Nonempty (Packet n F) := by
  have hprime : p.Prime := Fact.out
  have h2 : p ≠ 2 := by omega
  have hcop : p.Coprime (8 * n) := Nat.coprime_mul_iff_right.mpr
    ⟨((Nat.coprime_primes hprime Nat.prime_two).mpr h2).pow_right 3, hc⟩
  have hn' : 8 * n ≠ 0 := mul_ne_zero (by decide) hn
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  let e := ZMod.chineseRemainder hcop
  have hpair : IsUnit ((-(u : ZMod p)), (-1 : ZMod (8 * n))) :=
    Prod.isUnit_iff.mpr ⟨u.isUnit.neg, isUnit_one.neg⟩
  obtain ⟨q, hq4, hq, hres⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (hpair.map e.symm) 4
  have he := congrArg e hres
  rw [map_natCast, e.apply_symm_apply] at he
  have hqp : (q : ZMod p) = -(u : ZMod p) := congrArg Prod.fst he
  have hqn : (q : ZMod (8 * n)) = -1 := congrArg Prod.snd he
  have hmod : -(q : ℤ) ≡ 1 [ZMOD (8 * n : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_natCast, hqn, neg_neg, Int.cast_one]
  have hs := Seed.congruent_class (dvd_mul_right 8 n) hmod
  have hsq : Squarefree (-(q : ℤ)) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact hq.squarefree
  obtain ⟨F, hF⟩ := exists_domain _ hsq (by omega) (hs.1.of_dvd (by decide))
  refine ⟨F, ?_, ?_, packet_of_congruent (by rwa [hF])⟩
  · rw [SplitField, hF]
    exact ⟨by omega, hs.1, fun t ht =>
      hs.2 t (Nat.primeFactors_mono (dvd_mul_left n 8) hn' ht)⟩
  · rw [hF, legendreSym, Int.cast_neg, Int.cast_natCast, hqp, neg_neg]
    exact hu

#print axioms inert_packet

end PrimeTwists.Elliptic
