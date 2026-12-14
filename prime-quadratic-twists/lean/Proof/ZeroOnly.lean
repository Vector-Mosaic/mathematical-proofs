import PrimeTwists
import RankWitness

/-!
# Signed prime twists from the rank-zero implication

A nonzero central value rules out points of infinite order on the fixed
twist when the varying twist has negative sign. Biquadratic descent then
gives a rational point of infinite order on the varying twist.
-/

namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

/-- The only implication from a central value to arithmetic rank used here. -/
def CentralRankZero : Prop :=
  ∀ (E : ShortCurve) (f : ℂ → ℂ), Continues E f → f 1 ≠ 0 → E.rank = 0

private theorem varying_positive {B : ShortCurve} {D d : ℤ}
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) (hneg : D * d < 0)
    (Y : ClassPoint B D d) (hy : addOrderOf Y.point = 0)
    (hzero : (B.twist D hD).rank = 0) : 0 < (B.twist d hd).rank := by
  have hc := Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) hneg
  rcases Tate.biquadratic_descent B hD hd Y.qD Y.qd Y.point cc hc Y.eigen hy with
    ⟨R, hR, _⟩ | ⟨R, hR, _⟩
  · exact ((rank_of_nontorsion _ R hR).ne' hzero).elim
  · exact rank_of_nontorsion _ R hR

/-- A single transferred class witnesses the rank dichotomy. The derivative
criterion is used for the seed and for the positive root number. In the
negative case the fixed twist has analytic order zero, so descent gives
positive rank on the prime twist. -/
theorem prime_zero_iff {C : CMCollection} {N : ShortCurve → ℕ}
    {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ} {E : ShortCurve}
    {M : ℕ} {a : ℤ} (P : PairedFamily N w L E M a)
    (hnf : NewformInput ComplexAdic.embedding) (hc : CMInput N C)
    (gz : GrossZagier N C L) (zero : CentralRankZero) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors a p ∧
      ∃ hp : p.Prime, ((E.primeTwist p hp).rank = 0 ↔ (w (E.primeTwist p hp) : ℤ) = 1) := by
  obtain ⟨Y, hY⟩ := hc.seed _ _ _ P.seed_pair
  have ht := (P.criterion gz P.m₀_ne P.seed_pair Y hY).mpr P.seed_derivative
  apply (P.prime_points hnf hc Y hY ht).mono
  rintro p hp ⟨hM, ha, H, X, hX, hx⟩
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨hM, ha, hp, ?_⟩
  change (E.twist p hp').rank = 0 ↔ (w (E.twist p hp') : ℤ) = 1
  constructor
  · intro hz
    rcases Int.units_eq_one_or (w (E.twist p hp')) with hs | hs
    · simp [hs]
    have fixed : (P.B.twist P.D P.D_ne).rank = 0 := by
      obtain ⟨_, han, ho⟩ := P.D_order
      rw [P.opposite hp' hp.squarefree hM ha, hs] at ho
      exact zero _ _ (P.hL _) (han.analyticOrderAt_eq_zero.mp (by
        simpa [minimumRank] using ho))
    have hv := varying_positive P.D_ne (P.d_ne hp') (H.imag.trans (by decide)) X hx fixed
    rw [P.twist_eq hp'] at hv
    exact (hv.ne' hz).elim
  · intro hs
    have ho := (P.factor hp' hp.squarefree hM ha).mp ((P.criterion gz hp' H X hX).mp hx)
    have hL := P.hL (E.twist p hp')
    exact zero _ _ hL ((hL.analyticAt 1).analyticOrderAt_eq_zero.mp (by
      simpa [hs, minimumRank] using ho))

private theorem local_zero_iff {C : CMCollection} {w : ShortCurve → ℤˣ}
    (hnf : NewformInput ComplexAdic.embedding) (hw : ClassicalModularity conductor w)
    (reduction : ReductionInput conductor C) (split : Seed.SplitNonvanishing conductor)
    (height : Rankin.HeightFormula conductor C) (zero : CentralRankZero)
    (E : ShortCurve) {M : ℕ} {a : ℤ} (hM : M ≠ 0) (h8 : 8 ∣ M)
    (hN : (conductor E).primeFactors ⊆ M.primeFactors) (ha : IsCoprime a (M : ℤ)) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors a p ∧
      ∃ hp : p.Prime, ((E.primeTwist p hp).rank = 0 ↔ (w (E.primeTwist p hp) : ℤ) = 1) := by
  obtain ⟨L, hL, hFE⟩ := hw.modular.exists_L
  have hneg : (conductor E.negTwist).primeFactors ⊆ M.primeFactors := by
    intro p hp
    rcases E.negTwist_support hp with rfl | h'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 8) h8, hM⟩
    · exact hN h'
  obtain ⟨P⟩ := PairedFamily.exists hL hFE (hw.modular.rootRule (fun _ => rfl))
    (split.split hw.modular (fun _ => rfl) L hL) E hM h8 hN hneg ha
  exact prime_zero_iff P hnf reduction.geometric (height.grossZagier hw (fun _ => rfl) L hL) zero

/-- Positive proportions for rank zero and for positive rank among signed
prime twists. The two local prescriptions have opposite root numbers. -/
theorem signed_of_zero (C : CMCollection) (hnf : NewformInput ComplexAdic.embedding)
    (newform : EllipticModularity conductor) (reduction : ReductionInput conductor C)
    (split : Seed.SplitNonvanishing conductor) (height : Rankin.HeightFormula conductor C)
    (zero : CentralRankZero) (E : ShortCurve) : SignedSilverman E := by
  obtain ⟨w, hw⟩ := newform.signs
  have hE := (hw.modular E).choose
  have hn := (hw.modular E.negTwist).choose
  let M := 8 * conductor E * conductor E.negTwist
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hE.out) hn.out
  have h8 : 8 ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hN := Nat.primeFactors_mono
    (dvd_mul_of_dvd_left (dvd_mul_left (conductor E) 8) (conductor E.negTwist)) hM
  have hneg := Nat.primeFactors_mono (dvd_mul_left (conductor E.negTwist) (8 * conductor E)) hM
  have hr := (hw.modular.rootRule (fun _ => rfl) E).restrict
  have hpos : PrimeProportion fun p => ∃ hp : p.Prime,
      ((E.primeTwist p hp).rank = 0 ↔ (w E : ℤ) = 1) := by
    apply (local_zero_iff hnf hw reduction split height zero E hM h8 hN
      (a := 1) ⟨1, 0, by simp⟩).proportion.mono
    rintro p hp ⟨_, hl, hp', he⟩
    rw [hr.positive hN p hp hl] at he
    exact ⟨hp', he⟩
  have hmin : PrimeProportion fun p => ∃ hp : p.Prime,
      ((E.negPrimeTwist p hp).rank = 0 ↔ -(w E : ℤ) = 1) := by
    apply (local_zero_iff hnf hw reduction split height zero E.negTwist hM h8 hneg
      (a := -1) ⟨-1, 0, by simp⟩).proportion.mono
    rintro p hp ⟨_, hl, hp', he⟩
    rw [hr.negative hN p hp hl, E.negTwist_primeTwist] at he
    exact ⟨hp', he⟩
  rcases Int.units_eq_one_or (w E) with he | he
  · refine ⟨hpos.mono ?_, hmin.mono ?_⟩
    · rintro p _ ⟨hp, h⟩
      exact ⟨hp, .inl (h.mpr (by simp [he]))⟩
    · rintro p _ ⟨hp, h⟩
      exact ⟨hp, .inr (pos_iff_ne_zero.mpr (mt h.mp (by norm_num [he])))⟩
  · refine ⟨hmin.mono ?_, hpos.mono ?_⟩
    · rintro p _ ⟨hp, h⟩
      exact ⟨hp, .inr (h.mpr (by simp [he]))⟩
    · rintro p _ ⟨hp, h⟩
      exact ⟨hp, .inl (pos_iff_ne_zero.mpr (mt h.mp (by norm_num [he])))⟩

#print axioms prime_zero_iff
#print axioms signed_of_zero

end PrimeTwists.Varying
