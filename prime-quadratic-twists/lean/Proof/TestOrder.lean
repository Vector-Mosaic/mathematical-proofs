import KDSeed

/-!
# Detecting a seed by comparing two reductions

At good odd places, reduction preserves the entire 2-primary order of
a torsion point. For a genus sum of infinite order, the 2-primary
reduction order is unbounded even at inert primes outside a given finite set.
-/
noncomputable section
namespace PrimeTwists.Witness
open Canonical Varying Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

theorem preserves {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    {Y : Tate.Points B.model} (ht : addOrderOf Y ≠ 0) :
    (addOrderOf (s.red Y)).factorization 2 = (addOrderOf Y).factorization 2 := by
  have h : addOrderOf (s.red Y) ∣ addOrderOf Y := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hf := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero ht)
  apply le_antisymm
  · exact (Nat.factorization_le_iff_dvd hf.ne' ht).mpr h 2
  let d := addOrderOf Y
  let t := d.factorization 2
  let m := d / 2 ^ t
  have hm : 0 < m := Nat.ordCompl_pos 2 ht
  have he : 2 ^ t * m = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hT : (2 ^ t : ℕ) • (m • Y) = 0 := by
    rw [← mul_smul, he]
    exact addOrderOf_nsmul_eq_zero Y
  have hmul : addOrderOf (s.red Y) • (m • Y) = 0 := by
    apply s.faithful _ t
    · rw [smul_comm, hT, nsmul_zero]
    · rw [smul_comm, map_nsmul, map_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hmul
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hf.ne').mp
  have hh : 2 ^ t * m ∣ addOrderOf (s.red Y) * m := he.symm ▸ hmul
  exact (mul_dvd_mul_iff_right hm.ne').mp hh

/-- Compare one fixed reduction with another at a distinct good prime. -/
def Contrast (B : ShortCurve) (Y : Tate.Points B.model) : Prop :=
  ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime)
    (s : Fibre B p) (t : Fibre B q), p ≠ q ∧
      (addOrderOf (s.red Y)).factorization 2 < (addOrderOf (t.red Y)).factorization 2

theorem infinite {Y : Tate.Points B.model} (h : Contrast B Y) : addOrderOf Y = 0 := by
  obtain ⟨p,q,hp,hq,s,t,_,hlt⟩ := h
  by_contra ht
  rw [preserves s ht, preserves t ht] at hlt
  exact (lt_irrefl _) hlt

theorem iff_contrast (P : Parameter B (conductor B)) (S : Sheet B D d) :
    addOrderOf (S.value P.system) = 0 ↔ Contrast B (S.value P.system) := by
  refine ⟨?_,infinite⟩
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize P.system S R
  let Y := Z.toClass (artin_at P.specialize.cm.split)
  have hy : S.value P.system = Y.point := (S.value_eq R P.system).trans Z.h
  rw [hy]
  intro hi
  obtain ⟨p,hp,⟨s⟩⟩ := Fibre.some_fibre B
  have h := Y.detecting (S.h.imag.trans (by decide : (-4:ℤ) < 0)) hi
    ((addOrderOf (s.red Y.point)).factorization 2)
  obtain ⟨q,hq,hc,_,hqp,t,ht⟩ := Kummer.exists_prime_of_proportion
    (h.excluding hp.out.ne_zero).proportion
  exact ⟨p,q,hp,hqp,s,t,fun he => hq.coprime_iff_not_dvd.mp hc (he ▸ dvd_refl _),ht⟩

#print axioms preserves
#print axioms iff_contrast
end PrimeTwists.Witness
