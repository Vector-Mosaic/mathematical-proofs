import GlueAdeles

/-! # Integral basis of a single local index-p row lattice

Fix the determinant to be exactly the positive prime. The one-free-entry
triangular basis from the gluing argument then gives an integral matrix
without choosing any lift of a projective vector.
-/

open Matrix TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

theorem lift_index (p : Nat.Primes) (m : Orbit.Small (Local p))
    (hint : ∀ i j, ‖m i j‖ ≤ 1) (hdet : ‖m.det‖ = ‖(p.val : Local p)‖) :
    ∃ M : Orbit.Small ℤ, M.det = p.val ∧
      LocalUnit ((Int.castRingHom (Local p)).mapMatrix M * m⁻¹) := by
  have hp : (p.val : Local p) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hm : m.det ≠ 0 := norm_ne_zero_iff.mp (hdet.symm ▸ norm_ne_zero_iff.mpr hp)
  let a := (p.val : ℚ) ^ (pivot m).valuation
  let d := p.val / a
  have ha : a ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  have hd : a * d = p.val := mul_div_cancel₀ _ ha
  have hn : ‖(a : Local p)‖ = ‖pivot m‖ := by
    unfold a
    rw [Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow,
      Padic.norm_eq_zpow_neg_valuation (pivot_ne hm)]
  obtain ⟨w,hw⟩ := normalize (m := m) (a := (a : Local p)) (d := (d : Local p)) hm hn (by
    rw [← Rat.cast_mul, hd, Rat.cast_natCast, hdet])
  obtain ⟨z,hz,ho⟩ := primary p w
  let T := triangle a d z
  have hu : LocalUnit ((place p).mapMatrix T * m⁻¹) := by
    rw [show T = triangle a d z from rfl, map_triangle]
    exact hw _ hz
  have hI (i j) (q : Nat.Primes) : ‖(T i j : Local q)‖ ≤ 1 := by
    change ‖((place q).mapMatrix T) i j‖ ≤ 1
    by_cases hq : q = p
    · subst q
      have hmul : (place p).mapMatrix T * m⁻¹ * m = (place p).mapMatrix T := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hm.isUnit, Matrix.mul_one]
      rw [← hmul, Matrix.mul_apply, Fin.sum_univ_two]
      apply (Padic.nonarchimedean _ _).trans
      apply max_le <;> rw [norm_mul] <;>
        exact (mul_le_of_le_one_right (norm_nonneg _) (hint _ _)).trans (hu.1 _ _)
    · have ha' : ‖(a : Local q)‖ = 1 := by
        unfold a
        rw [Rat.cast_zpow, Rat.cast_natCast, norm_zpow, norm_other_prime q p hq, _root_.one_zpow]
      have hd' : ‖(d : Local q)‖ = 1 := by
        unfold d
        rw [Rat.cast_div, Rat.cast_natCast, norm_div, ha', norm_other_prime q p hq, div_one]
      rw [show T = triangle a d z from rfl, map_triangle]
      exact (triangle_unit ha' hd' (ho q hq)).1 i j
  let M : Orbit.Small ℤ := Matrix.of (fun i j => (T i j).num)
  have hM : (Int.castRingHom ℚ).mapMatrix M = T := by
    ext i j
    exact int_of_all_integral (T i j) (hI i j)
  refine ⟨M, ?_, ?_⟩
  · have he := congrArg Matrix.det hM
    rw [← RingHom.map_det, show T = triangle a d z from rfl, det_triangle, hd] at he
    change (M.det : ℚ) = p.val at he
    exact_mod_cast he
  · have he : (Int.castRingHom (Local p)).mapMatrix M = (place p).mapMatrix T := by
      rw [← hM]
      ext i j
      simp [place]
    rwa [he]

end TwoMarked.Glue

