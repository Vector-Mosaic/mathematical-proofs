import TestSingleTorsion

/-!
# One good reduction detects a genus sum of infinite order

A reduction whose order is divisible by four suffices. An even order
suffices if the rational curve has no nonzero rational two-torsion.
Both conditions are necessary when the detecting place is allowed to vary.
-/

noncomputable section
namespace PrimeTwists.Witness
open Canonical Varying Elliptic.Specialize ComplexAdic
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- Divisibility of a single reduction order at some good odd prime. -/
def Single (B : ShortCurve) (Y : Tate.Points B.model) (k : ℕ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (s : Fibre B p), 2 ^ k ∣ addOrderOf (s.red Y)

theorem Single.dvd {Y : Tate.Points B.model} {k : ℕ} (h : Single B Y k) :
    2 ^ k ∣ addOrderOf Y := by
  obtain ⟨p,hp,s,hs⟩ := h
  exact hs.trans (addOrderOf_dvd_of_nsmul_eq_zero
    (by rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]))

private theorem packet_single (P : Parameter B (conductor B)) (S : Sheet B D d) (k : ℕ)
    (hu : ∀ Y : ClassPoint B D d, addOrderOf Y.point ≠ 0 → ¬ 2 ^ k ∣ addOrderOf Y.point) :
    addOrderOf (S.value P.system) = 0 ↔ Single B (S.value P.system) k := by
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize P.system S R
  let Y := Z.toClass (artin_at P.specialize.cm.split)
  have hy : S.value P.system = Y.point := (S.value_eq R P.system).trans Z.h
  rw [hy]
  refine ⟨fun hi => ?_,fun h => Classical.byContradiction fun ht => hu Y ht h.dvd⟩
  have h := Y.detecting (S.h.imag.trans (by decide : (-4:ℤ) < 0)) hi k
  obtain ⟨p,_,_,hp,s,hs⟩ := Kummer.exists_prime_of_proportion h.proportion
  exact ⟨p,hp,s,(Nat.prime_two.pow_dvd_iff_le_factorization
    (s.positive_order (Y.source s)).ne').mpr hs.le⟩

theorem iff_single (P : Parameter B (conductor B)) (S : Sheet B D d) :
    addOrderOf (S.value P.system) = 0 ↔ Single B (S.value P.system) 2 :=
  packet_single P S 2 (fun Y => four_not_dvd Y S.h)

theorem iff_single_noTwo (P : Parameter B (conductor B)) (S : Sheet B D d) (hn : NoTwo B) :
    addOrderOf (S.value P.system) = 0 ↔ Single B (S.value P.system) 1 :=
  packet_single P S 1 (fun Y => two_not_dvd Y S.h hn)

theorem single_test (P : Parameter B (conductor B)) (S : Sheet B D d)
    (h : Single B (S.value P.system) 2) : Test B :=
  ⟨P,D,d,S,(iff_contrast P S).mp ((iff_single P S).mpr h)⟩

theorem single_test_noTwo (P : Parameter B (conductor B)) (S : Sheet B D d)
    (hn : NoTwo B) (h : Single B (S.value P.system) 1) : Test B :=
  ⟨P,D,d,S,(iff_contrast P S).mp ((iff_single_noTwo P S hn).mpr h)⟩

/-- One reduction of order divisible by four gives the two ranks, with
opposite twisting signs fixed before the prime varies. -/
theorem standard_single (hnf : NewformInput embedding)
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : Parameter (ShortCurve.ofWeierstrass W) (conductor (ShortCurve.ofWeierstrass W)))
    (S : Sheet (ShortCurve.ofWeierstrass W) D d)
    (h : Single (ShortCurve.ofWeierstrass W) (S.value P.system) 2) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1) :=
  standard hnf W (single_test P S h)

/-- When the rational two-torsion is trivial it suffices to find an even order. -/
theorem standard_single_noTwo (hnf : NewformInput embedding)
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : Parameter (ShortCurve.ofWeierstrass W) (conductor (ShortCurve.ofWeierstrass W)))
    (S : Sheet (ShortCurve.ofWeierstrass W) D d)
    (hn : NoTwo (ShortCurve.ofWeierstrass W))
    (h : Single (ShortCurve.ofWeierstrass W) (S.value P.system) 1) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1) :=
  standard hnf W (single_test_noTwo P S hn h)

#print axioms iff_single
#print axioms iff_single_noTwo
#print axioms standard_single
#print axioms standard_single_noTwo
end PrimeTwists.Witness
