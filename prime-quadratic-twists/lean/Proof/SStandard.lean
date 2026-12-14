import SStandardTwist
import SFClasses

/-!
# Two signed prime classes with exact ranks and finite Sha

For each class the two conclusions apply to the same twist at every
prime in that class. The opposite signs come from the two factors of
the negative discriminant of the original genus sum.
-/

noncomputable section
namespace PrimeTwists.Witness
open Canonical Varying ComplexAdic ShaProof
open scoped Classical WeierstrassCurve

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- The second argument of the quadratic algebra is the negative of
the twisting parameter. -/
private def twistAt (W : WeierstrassCurve ℚ) (x : ℚ) (j : Cardinal) : Prop :=
  Module.rank ℤ (W.quadraticTwistOf 0 x).toAffine.Point = j ∧
    Finite (W.quadraticTwistOf 0 x).sha

private theorem twistAt_of_short (a : ℚ) (ha : a ≠ 0) {j : Cardinal}
    (hr : ((ShortCurve.ofWeierstrass W).twist a ha).rank = j)
    (hf : ShaFinite ((ShortCurve.ofWeierstrass W).twist a ha)) :
    twistAt W (-a) j :=
  ⟨(general_twist_rank W a ha).trans hr, (general_twist_finite_sha W a ha).mpr hf⟩

private theorem standard_class {M : ℕ} {d : ℤ} {j : Cardinal}
    (h : AtRankFinite (ShortCurve.ofWeierstrass W) M d j) :
    ChebotarevClass fun p => twistAt W (if 0 < d then -(p : ℚ) else (p : ℚ)) j := by
  apply h.mono
  rintro p _ ⟨_,_,hp,hr,hf⟩
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hd : 0 < d
  · rw [ite_eq_left hd] at hr hf ⊢
    exact twistAt_of_short W p hp' hr hf
  · rw [ite_eq_right hd] at hr hf ⊢
    simpa only [neg_neg] using twistAt_of_short W (-p) (neg_ne_zero.mpr hp') hr hf

private theorem opposite {M M' : ℕ} {D d : ℤ} (hs : D * d < 0)
    (h₀ : AtRankFinite (ShortCurve.ofWeierstrass W) M D 0)
    (h₁ : AtRankFinite (ShortCurve.ofWeierstrass W) M' d 1) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => twistAt W (-((e : ℤ) : ℚ) * (p : ℚ)) 0) ∧
      (ChebotarevClass fun p => twistAt W (((e : ℤ) : ℚ) * (p : ℚ)) 1) := by
  rcases mul_neg_iff.mp hs with ⟨hD,hd⟩ | ⟨hD,hd⟩
  · exact ⟨1, by simpa [hD] using standard_class W h₀,
      by simpa [not_lt_of_ge hd.le] using standard_class W h₁⟩
  · exact ⟨-1, by simpa [not_lt_of_ge hD.le] using standard_class W h₀,
      by simpa [hd] using standard_class W h₁⟩

/-- One finite comparison gives opposite signs with exact ranks zero
and one, each on a Chebotarev class with finite Shafarevich–Tate group. -/
theorem standard_finite (hnf : NewformInput embedding)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Test (ShortCurve.ofWeierstrass W)) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p =>
        Module.rank ℤ (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0 ∧
        Finite (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).sha) ∧
      (ChebotarevClass fun p =>
        Module.rank ℤ (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1 ∧
        Finite (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).sha) := by
  let B := ShortCurve.ofWeierstrass W
  obtain ⟨P,D,d,S,hs⟩ := h
  have hM : 0 < 8 * conductor B := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (conductor_ne B))
  have hN := Nat.primeFactors_mono (dvd_mul_left (conductor B) 8) hM.ne'
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast S.h.fixed.ne_zero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast S.h.varying.ne_zero
  have hb : 2 < d.natAbs := by have := S.h.modd.eq; have := S.h.other; omega
  obtain ⟨hr,h₁,h₂⟩ := class_ranks_finite hnf P S hb (infinite hs) hD hd hM
    (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) S.h) hM (dvd_mul_right _ _) hN
    (pair_avoids (conductor_ne B) (reverse_pair S.h hb))
  have hx := S.h.imag.trans (by decide : (-4 : ℤ) < 0)
  rcases alternatives hr with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha] at h₂ <;> rw [hb] at h₁
  · exact opposite W hx h₂ h₁
  · exact opposite W (by rw [mul_comm]; exact hx) h₁ h₂

#print axioms standard_finite

end PrimeTwists.Witness
