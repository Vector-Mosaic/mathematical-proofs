import UpperFieldRoot
import Division

/-! # Recovering the original cubic from a short generator -/

noncomputable section
open scoped Classical NumberField
open NumberField Module IntermediateField Polynomial
namespace TwoMarked.UpperBound

variable (K : Type) [Field K] [NumberField K]

theorem monic_generator (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (u : K) (hroot : aeval u P.toPoly = 0) (hgen : Algebra.adjoin ℚ ({u} : Set K) = ⊤) :
    Irreducible (P.toPoly.map (algebraMap ℤ ℚ)) := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) u
  let b := PowerBasis.ofAdjoinEqTop hi hgen
  have hd : (minpoly ℚ u).natDegree = 3 :=
    b.natDegree_minpoly.trans (b.finrank.symm.trans hK)
  have heval : aeval u (P.toPoly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap,hroot]
  have hp := Cubic.monic_of_a_eq_one hm
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (hp.map _)
    (minpoly.dvd _ _ heval) (by
      rw [hd,hp.natDegree_map,Cubic.natDegree_of_a_ne_zero (show P.a ≠ 0 by rw [hm]; decide)])]
  exact minpoly.irreducible hi

theorem unshift {x : Label} {u : K}
    (he : u^3 + (Division.coeff x).1 * u + (Division.coeff x).2 = 0) :
    cubic x ((u-3*(x.1 : K)^2)/36) = 0 := by
  have h := Division.root_shift x ((u-3*(x.1 : K)^2)/36)
  rw [show 36*((u-3*(x.1 : K)^2)/36)+3*(x.1 : K)^2 = u by ring,he] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem short_irreducible (hK : finrank ℚ K = 3) {x : Label} {u : K}
    (he : u^3 + (Division.coeff x).1 * u + (Division.coeff x).2 = 0)
    (hgen : Algebra.adjoin ℚ ({u} : Set K) = ⊤) : ¬ Reducible x := by
  obtain hi := monic_generator K hK (Division.poly x) rfl u
    ((Division.eval_short x u).trans he) hgen
  rintro ⟨z,hz⟩
  let y := 36*z+3*(x.1:ℚ)^2
  have hy : aeval ((algebraMap ℚ ℚ) y)
      ((Division.poly x).toPoly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, Algebra.algebraMap_self_apply,Division.eval_short]
    unfold y
    rw [Division.root_shift,hz,mul_zero]
  have hm : (Division.poly x).toPoly.Monic := Cubic.monic_of_a_eq_one rfl
  have hdeg := congrArg Polynomial.natDegree
    (minpoly.eq_of_irreducible_of_monic hi hy (hm.map _))
  rw [minpoly.eq_X_sub_C,natDegree_X_sub_C,hm.natDegree_map,
    Cubic.natDegree_of_a_ne_zero one_ne_zero] at hdeg
  contradiction

/-- The exact height N may lie strictly between two twelfth powers. -/
theorem cutoff_power {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    (N : ℝ)^(ε/12) ≤ 2^ε * (Nat.nthRoot 12 N : ℝ)^ε := by
  obtain rfl|hN := Nat.eq_zero_or_pos N
  · rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
    positivity
  let H := Nat.nthRoot 12 N
  have hH : 1 ≤ H := (Nat.le_nthRoot_iff (by decide)).mpr (by rw [one_pow]; exact hN)
  have hh : (N : ℝ) ≤ (2*(H : ℝ))^12 := by
    have hi : N ≤ (2*H)^12 := (Nat.lt_pow_nthRoot_add_one (by decide) N).le.trans
      (Nat.pow_le_pow_left (show H + 1 ≤ 2*H by omega) _)
    exact_mod_cast hi
  apply (Real.rpow_le_rpow (by positivity) hh (show 0 ≤ ε/12 by positivity)).trans
  rw [← Real.rpow_natCast_mul (by positivity),show (↑(12:ℕ) : ℝ)*(ε/12)=ε by push_cast; ring,
    Real.mul_rpow (by norm_num) (by positivity)]

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.short_irreducible
