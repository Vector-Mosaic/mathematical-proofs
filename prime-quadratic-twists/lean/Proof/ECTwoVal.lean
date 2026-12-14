import ECBase

/-!
# Valuations along the two-isogeny parametrization

Above a nonintegral j, at most one parameter is small. Each remaining
parameter gives a neighbor whose valuation is the square root of that
of j and still greater than one.
-/

namespace PrimeTwists.Elliptic.Specialize

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (h2 : v 2 = 1)

include h2

private theorem val_sixteen : v 16 = 1 := by
  rw [show (16 : K) = 2^4 by norm_num, map_pow, h2, one_pow]

theorem lower_neighbor {j j' t : K} (hj : 1 < v j)
    (h : j*t = (t+16)^3) (h' : j'*t^2 = (t+256)^3) (ht : ¬v t < 1) :
    1 < v j' ∧ v j' < v j := by
  have h16 := val_sixteen v h2
  have h256 : v 256 = 1 := by
    rw [show (256 : K) = 16^2 by norm_num, map_pow, h16, one_pow]
  have h₁ := congrArg v h
  rw [map_mul, map_pow] at h₁
  have hgt : 1 < v t := by
    refine lt_of_le_of_ne (le_of_not_gt ht) fun he => ?_
    have hb := v.map_add_le he.symm.le h16.le
    rw [← he, mul_one] at h₁
    exact hj.not_ge (h₁.trans_le (pow_le_one₀ zero_le hb))
  have h₀ := (zero_lt_one.trans hgt).ne'
  have e : v j = v t ^ 2 := by
    apply mul_right_cancel₀ h₀
    rw [h₁, v.map_add_eq_of_lt_left (h16.trans_lt hgt), ← pow_succ]
  have e' : v j' = v t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h₀)
    have h'v := congrArg v h'
    rw [map_mul, map_pow, map_pow, v.map_add_eq_of_lt_left (h256.trans_lt hgt)] at h'v
    rw [h'v, ← pow_succ']
  rw [e, e', sq]
  exact ⟨hgt, lt_mul_of_one_lt_right (zero_lt_one.trans hgt) hgt⟩

theorem small_unique {j t u : K} (hj : 1 < v j) (ht : v t < 1) (hu : v u < 1)
    (h : j*t = (t+16)^3) (h' : j*u = (u+16)^3) : t = u := by
  by_contra hne
  have he : j = (t+16)^2 + (t+16)*(u+16) + (u+16)^2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h - h'
  have h16 := val_sixteen v h2
  have ht' := (v.map_add_eq_of_lt_right (ht.trans_eq h16.symm)).trans h16
  have hu' := (v.map_add_eq_of_lt_right (hu.trans_eq h16.symm)).trans h16
  apply hj.not_ge
  rw [he]
  refine v.map_add_le (v.map_add_le ?_ ?_) ?_ <;>
    simp only [map_mul, map_pow, ht', hu', one_pow, one_mul, le_refl]

#print axioms lower_neighbor
#print axioms small_unique
end PrimeTwists.Elliptic.Specialize
