import TestOrder

/-!
# From one finite comparison to two classes of primes

Each twisting sign is fixed before the prime varies. The two ranks are
exactly zero and one, respectively, and the final conclusion uses a
general rational Weierstrass equation.
-/
noncomputable section
namespace PrimeTwists.Witness
open Canonical Varying Elliptic.Specialize ComplexAdic
open scoped Classical WeierstrassCurve

/-- A rational map on cyclic pairs and one genus sum detected
by comparing the orders of its images at two good places. -/
def Test (B : ShortCurve) : Prop :=
  ∃ (P : Parameter B (conductor B)) (D d : ℤ) (S : Sheet B D d),
    Contrast B (S.value P.system)

theorem test_of_periods (modular : PrimeModularity)
    (h : Elliptic.Specialize.GrossZagier) (B : ShortCurve) : Test B := by
  choose P hp using h
  let X : Images := fun B => (P B).images
  obtain ⟨cm,hg⟩ := images_for P hp
  let a := artin cm.cm.split
  have hn := modularity modular
  obtain ⟨D,d,S,_,hy⟩ := Descent.seed_sheet hn
    (reduction_of_geometry a (geometry cm.cm.reduction)) (Moment.nonvanishing hn)
    (height (height_of_derivative a hg)) B
  refine ⟨P B,D,d,S,(iff_contrast (P B) S).mp ?_⟩
  unfold Sheet.value Sheet.points
  rw [(P B).system_eq]
  exact hy

theorem exact_ranks (hnf : NewformInput embedding) (B : ShortCurve) (h : Test B) :
    ∃ b : Bool,
      (ChebotarevClass fun p => ∃ hp : p.Prime,
        (if b then B.primeTwist p hp else B.negPrimeTwist p hp).rank = 0) ∧
      (ChebotarevClass fun p => ∃ hp : p.Prime,
        (if b then B.negPrimeTwist p hp else B.primeTwist p hp).rank = 1) := by
  obtain ⟨P,D,d,S,hs⟩ := h
  have hM : 0 < 8 * conductor B := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (conductor_ne B))
  have hN := Nat.primeFactors_mono (dvd_mul_left (conductor B) 8) hM.ne'
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast S.h.fixed.ne_zero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast S.h.varying.ne_zero
  have hb : 2 < d.natAbs := by have := S.h.modd.eq; have := S.h.other; omega
  have cm := P.specialize.cm
  have bound := Descent.genus_bound P (X := P.system) (fun _ _ _ _ => by rw [P.system_eq])
  obtain ⟨hr,h₁,h₂⟩ := class_ranks hnf cm.split cm.reduction bound S hb
    (infinite hs) hD hd hM (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) S.h)
    hM (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) (reverse_pair S.h hb))
  have hx := mul_neg_iff.mp (S.h.imag.trans (by decide : (-4:ℤ) < 0))
  unfold AtRank at h₁ h₂
  rcases alternatives hr with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha] at h₂ <;> rw [hb] at h₁
  · rcases hx with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact ⟨true,h₂.mono (fun _ _ v => by simpa [h] using v.2.2),
        h₁.mono (fun _ _ v => by simpa [not_lt_of_ge h'.le] using v.2.2)⟩
    · exact ⟨false,h₂.mono (fun _ _ v => by simpa [not_lt_of_ge h.le] using v.2.2),
        h₁.mono (fun _ _ v => by simpa [h'] using v.2.2)⟩
  · rcases hx with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact ⟨false,h₁.mono (fun _ _ v => by simpa [not_lt_of_ge h'.le] using v.2.2),
        h₂.mono (fun _ _ v => by simpa [h] using v.2.2)⟩
    · exact ⟨true,h₁.mono (fun _ _ v => by simpa [h'] using v.2.2),
        h₂.mono (fun _ _ v => by simpa [not_lt_of_ge h.le] using v.2.2)⟩

/-- The two signs may be taken opposite, independently of the prime. -/
theorem standard (hnf : NewformInput embedding)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Test (ShortCurve.ofWeierstrass W)) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1) := by
  let B := ShortCurve.ofWeierstrass W
  have hz (p : ℕ) (hp : p.Prime) :
      Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point = (B.negPrimeTwist p hp).rank := by
    have he := general_twist_rank W (-(p : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
    rw [neg_neg] at he
    exact he
  have hu (p : ℕ) (hp : p.Prime) :
      Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point = (B.primeTwist p hp).rank :=
    general_twist_rank W p (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨b,h₀,h₁⟩ := exact_ranks hnf B h
  cases b
  · refine ⟨-1,h₀.mono ?_,h₁.mono ?_⟩
    · rintro p _ ⟨hp,hp'⟩
      rw [show -(((-1 : ℤˣ) : ℤ) : ℚ) * (p : ℚ) = (p : ℚ) by norm_num]
      exact (hz p hp).trans hp'
    · rintro p _ ⟨hp,hp'⟩
      rw [show (((-1 : ℤˣ) : ℤ) : ℚ) * (p : ℚ) = -(p : ℚ) by norm_num]
      exact (hu p hp).trans hp'
  · refine ⟨1,h₀.mono ?_,h₁.mono ?_⟩
    · rintro p _ ⟨hp,hp'⟩
      rw [show -(((1 : ℤˣ) : ℤ) : ℚ) * (p : ℚ) = -(p : ℚ) by norm_num]
      exact (hu p hp).trans hp'
    · rintro p _ ⟨hp,hp'⟩
      rw [show (((1 : ℤˣ) : ℤ) : ℚ) * (p : ℚ) = (p : ℚ) by norm_num]
      exact (hz p hp).trans hp'

#print axioms test_of_periods
#print axioms exact_ranks
#print axioms standard
end PrimeTwists.Witness
