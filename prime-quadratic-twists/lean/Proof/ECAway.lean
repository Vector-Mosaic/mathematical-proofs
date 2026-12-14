import ECBase
import PrimeTwists.Fibre
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-!
# Prime-to-p torsion at good reduction

The valuation on the geometric field need not be discrete. At a point
of order dividing n the squared division polynomial vanishes and its
leading coefficient n² is a unit when n is prime to p. Hence the abscissa
is integral. This excludes poles from the kernel of specialization.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

def Away {A : Type} [AddCommGroup A] (p : ℕ) (P : A) : Prop :=
  ∃ n : ℕ, p.Coprime n ∧ n • P = 0

namespace Away
variable {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {p : ℕ} {P Q : A}

theorem zero (p : ℕ) : Away p (0 : A) := ⟨1, Nat.coprime_one_right _, one_smul _ _⟩

theorem map (hP : Away p P) (f : A →+ A') : Away p (f P) := by
  obtain ⟨n, hn, h⟩ := hP
  exact ⟨n, hn, by rw [← map_nsmul, h, map_zero]⟩

theorem neg (hP : Away p P) : Away p (-P) := by
  obtain ⟨n, hn, h⟩ := hP
  exact ⟨n, hn, by rw [smul_neg, h, neg_zero]⟩

theorem add (hP : Away p P) (hQ : Away p Q) : Away p (P + Q) := by
  obtain ⟨n, hn, hx⟩ := hP
  obtain ⟨m, hm, hy⟩ := hQ
  refine ⟨n*m, Nat.coprime_mul_iff_right.mpr ⟨hn, hm⟩, ?_⟩
  rw [smul_add, mul_smul, mul_smul, hy, smul_zero, smul_comm, hx, smul_zero, add_zero]

theorem sub (hP : Away p P) (hQ : Away p Q) : Away p (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem nsmul (hP : Away p P) (m : ℕ) : Away p (m • P) := by
  obtain ⟨n, hn, h⟩ := hP
  exact ⟨n, hn, by rw [smul_comm, h, smul_zero]⟩

end Away

theorem away_infinite {K : Type} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h2 : (2 : K) ≠ 0) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Set.Infinite {P : W.toAffine.Point | Away p P} := by
  let S := {P : W.toAffine.Point | Away p P}
  change S.Infinite
  intro h
  let _ : Fintype S := h.fintype
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Nat.card S) (show 1 < (2 : ℕ) by norm_num)
  have hc : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun hd => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd))
  let T := AddSubgroup.torsionBy W.toAffine.Point ((2^k : ℕ) : ℤ)
  let f : T → S := fun x => ⟨x.val, 2^k, hc.pow_right k,
    AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩
  have hcard : Nat.card T ≤ Nat.card S := Nat.card_le_card_of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))
  have ht : Nat.card T = (2^k)^2 := by
    unfold T
    rw [W.natCard_torsionBy (by push_cast; exact pow_ne_zero k h2),
      Int.natAbs_natCast]
  rw [ht] at hcard
  exact hk.not_ge (le_trans (Nat.le_self_pow (by decide) _) hcard)

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    {W : WeierstrassCurve Tate.K} [W.IsIntegral s.v.valuationSubring]
    [(integralModel s.v.valuationSubring W).IsElliptic]

omit [(integralModel s.v.valuationSubring W).IsElliptic] in
private theorem integral_x {x y : Tate.K} (h : W.toAffine.Nonsingular x y)
    {n : ℕ} (hn : p.Coprime n) (hx : n • Point.some x y h = 0) : s.v x ≤ 1 := by
  have hroot := (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h (n : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))
  have hv : s.v (((n : ℕ) : ℤ) : Tate.K) = 1 :=
    Tate.int_unit_of_coprime s.v s.above (d := (n : ℤ)) hn
  have hn0 : (n : s.v.valuationSubring) ≠ 0 := by
    intro hz
    have h0 := congrArg (algebraMap s.v.valuationSubring Tate.K) hz
    rw [map_natCast, map_zero] at h0
    rw [Int.cast_natCast, h0, map_zero] at hv
    exact zero_ne_one hv
  let C := integralModel s.v.valuationSubring W
  have he : W.ΨSq n = (C.ΨSq n).map (algebraMap s.v.valuationSubring Tate.K) := by
    rw [← map_ΨSq, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq]
  rw [he, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
  have hint := isIntegral_leadingCoeff_smul _ _ hroot
  rw [C.leadingCoeff_ΨSq (by rwa [Int.cast_natCast]), Algebra.smul_def, map_pow, map_intCast] at hint
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hle : s.v (algebraMap s.v.valuationSubring Tate.K a) ≤ 1 := a.property
  rwa [ha, map_mul, map_pow, hv, one_pow, one_mul] at hle

theorem reduce_zero {P : W.toAffine.Point} (hP : Away p P) (hz : Point.reductionHom s.v P = 0) :
    P = 0 := by
  rcases (Point.reductionHom_eq_zero_iff s.v P).mp hz with h | h
  · exact h
  rcases P with _ | ⟨x,y,hxy⟩
  · rfl
  obtain ⟨n, hn, hx⟩ := hP
  exact False.elim ((integral_x s hxy hn hx).not_gt h)

theorem reduce_injective :
    Set.InjOn (Point.reductionHom s.v (W := W.toAffine)) {P | Away p P} := by
  intro P hP Q hQ h
  exact sub_eq_zero.mp (reduce_zero s (Away.sub hP hQ) (by rw [map_sub, h, sub_self]))

theorem reduce_order {P : W.toAffine.Point} (hp : Away p P) :
    addOrderOf (Point.reductionHom s.v P) = addOrderOf P := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply reduce_zero s (hp.nsmul _)
    rw [map_nsmul, addOrderOf_nsmul_eq_zero]

theorem reduce_coords (P : W.toAffine.Point) (hp : Point.reductionHom s.v P ≠ 0) :
    ∃ x y : s.v.valuationSubring, ↑x = P.xCoord ∧ ↑y = P.yCoord ∧
      residue _ x = (Point.reductionHom s.v P).xCoord ∧
      residue _ y = (Point.reductionHom s.v P).yCoord := by
  rcases P with _ | ⟨x,y,h⟩
  · exact False.elim (hp (map_zero _))
  have hx : s.v x ≤ 1 := le_of_not_gt fun hgt => hp (Point.reductionHom_some_of_one_lt s.v h hgt)
  have hy := valuation_y_le_one_of_valuation_x_le_one s.v h.left hx
  have hns := (some_mem_nonsingularReduction_iff s.v h hx).mp (by simp)
  refine ⟨⟨x,hx⟩, ⟨y,hy⟩, rfl, rfl, ?_⟩
  rw [Point.reductionHom_some_of_valuation_le_one s.v h hx hns]
  exact ⟨rfl, rfl⟩

/-- Injectivity between two groups of order n² gives surjectivity. -/
theorem reduce_surjective [W.IsElliptic] {n : ℕ} (hn : p.Coprime n)
    (Q : ((integralModel s.v.valuationSubring W).map (residue _)).toAffine.Point)
    (hQ : n • Q = 0) :
    ∃ P : W.toAffine.Point, n • P = 0 ∧ Point.reductionHom s.v P = Q := by
  let V := (integralModel s.v.valuationSubring W).map (residue _)
  let X := AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)
  let Y := AddSubgroup.torsionBy V.toAffine.Point (n : ℤ)
  let f : X → Y := fun P => ⟨Point.reductionHom s.v P.val, AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
  have hf : Function.Injective f := by
    intro P R h
    apply Subtype.ext
    apply reduce_injective (W := W) s
    · exact ⟨n, hn, AddSubgroup.torsionBy.nsmul_iff.mp P.property⟩
    · exact ⟨n, hn, AddSubgroup.torsionBy.nsmul_iff.mp R.property⟩
    · exact congrArg (fun z : Y => z.val) h
  have hnk : (n : s.field) ≠ 0 := fun hz =>
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp hn ((CharP.cast_eq_zero_iff s.field p _).mp hz)
  have hn0 : n ≠ 0 := fun hz => hnk (by rw [hz, Nat.cast_zero])
  have hX : Nat.card X = n^2 :=
    W.natCard_torsionBy (n := (n : ℤ)) (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hn0)
  have hY : Nat.card Y = n^2 :=
    V.natCard_torsionBy (n := (n : ℤ)) (by rw [Int.cast_natCast]; exact hnk)
  have : Finite Y := Nat.finite_of_card_ne_zero (hY.trans_ne (pow_ne_zero 2 hn0))
  obtain ⟨P,hP⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, hX.trans hY.symm⟩).2 ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩
  exact ⟨P.val, AddSubgroup.torsionBy.nsmul_iff.mp P.property, congrArg (fun z : Y => z.val) hP⟩

#print axioms reduce_injective
#print axioms reduce_surjective
#print axioms reduce_order
#print axioms reduce_coords
#print axioms away_infinite

end PrimeTwists.Elliptic.Specialize
