import ECFamilyJ
import ECFamilyIso
import ECGoodExists

/-!
# Integral CM families at every valuation

Two distinct degree-two kernels imply that all the j-invariants in a
split family are integral, including at valuations above two. Two
equations with one parameter then give good reduction over the
algebraically closed field, with no restriction on residue characteristic.
-/

noncomputable section
namespace PrimeTwists.Descent

open Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem vnat (v : Valuation K Γ) (n : ℕ) : v (n : K) ≤ 1 :=
  natCast_mem v.valuationSubring n

/-- If the marked parameter is nonintegral, it gives a strictly smaller
nonintegral neighbour. The constants 16 and 256 need only be integral. -/
private theorem lower_of_gt (v : Valuation K Γ) {j j' t : K}
    (h : j * t = (t + 16)^3) (h' : j' * t^2 = (t + 256)^3) (ht : 1 < v t) :
    1 < v j' ∧ v j' < v j := by
  have h16 : v 16 ≤ 1 := by simpa using vnat v 16
  have h256 : v 256 ≤ 1 := by simpa using vnat v 256
  have h₀ := (zero_lt_one.trans ht).ne'
  have e : v j = v t ^ 2 := by
    apply mul_right_cancel₀ h₀
    rw [← map_mul, h, map_pow, v.map_add_eq_of_lt_left (h16.trans_lt ht), ← pow_succ]
  have e' : v j' = v t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h₀)
    rw [← map_pow, ← map_mul, h', map_pow, map_pow, v.map_add_eq_of_lt_left (h256.trans_lt ht),
      ← pow_succ']
  rw [e, e', sq]
  exact ⟨ht, lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht⟩

/-- Two integral parameters with the same nonintegral j coincide. -/
private theorem unique_of_le (v : Valuation K Γ) {j t u : K}
    (hj : 1 < v j) (ht : v t ≤ 1) (hu : v u ≤ 1)
    (h : j*t = (t+16)^3) (h' : j*u = (u+16)^3) : t = u := by
  by_contra hne
  have he : j = (t+16)^2 + (t+16)*(u+16) + (u+16)^2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h - h'
  have h16 : v 16 ≤ 1 := by simpa using vnat v 16
  have ht' := v.map_add_le ht h16
  have hu' := v.map_add_le hu h16
  apply hj.not_ge
  rw [he]
  refine v.map_add_le (v.map_add_le ?_ ?_) ?_
  · rw [map_pow]
    exact pow_le_one₀ zero_le ht'
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ht').trans hu'
  · rw [map_pow]
    exact pow_le_one₀ zero_le hu'

variable [IsAlgClosed K]

section Family
variable [CharZero K]
  {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K} {n : ℕ}

/-- An ideal family with split 2 has integral j even above 2. -/
theorem bounded_j (D : Family K F ρ) (hs : Canonical.SplitField n F)
    (v : Valuation K Γ) (i : F.Pic) : v (D.W i).j ≤ 1 := by
  by_contra! hi
  let S := {r : F.Pic | 1 < v (D.W r).j}
  obtain ⟨r,hr,hmin⟩ := Set.exists_min_image S (fun j => v (D.W j).j)
    (Set.toFinite S) ⟨i,hi⟩
  change 1 < v (D.W r).j at hr
  have h0 : (D.W r).j ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact hr.not_ge zero_le_one
  have h1728 : (D.W r).j ≠ 1728 := by
    intro h
    apply hr.not_ge
    rw [h]
    simpa using vnat v 1728
  have bounded (j : F.Pic) (t : K)
      (h : (D.W r).j * t = (t + 16)^3) (h' : (D.W j).j * t^2 = (t + 256)^3) :
      v t ≤ 1 := by
    by_contra! ht
    obtain ⟨hj,hlt⟩ := lower_of_gt v h h' ht
    exact hlt.not_ge (hmin j hj)
  obtain ⟨j,k,φ,ψ,P,Q,hφ,hψ,hP,hQ,hPQ,h2P,h2Q,hφP,hψQ⟩ := two_neighbors D hs r
  obtain ⟨-,-,hp,hp'⟩ := two_formula φ hφ P hP hφP
  obtain ⟨-,-,hq,hq'⟩ := two_formula ψ hψ Q hQ hψQ
  apply mark_ne P Q h2P hP h2Q hQ hPQ h0 h1728
  exact unique_of_le v hr (bounded j _ hp hp') (bounded k _ hq hq') hp hq

#print axioms bounded_j
end Family


open Polynomial in
/-- A parameter measured from the zero of the discriminant.
Every root has value one. -/
private theorem unit_root (v : Valuation K Γ) {c d a : K} (n : ℕ)
    (hc : v c = 1) (hd : v d = 1) (ha : v a ≤ 1) :
    ∃ q : K, v q = 1 ∧ (q + c)^3 * (q + d)^n = a * q := by
  let P := (X + C c)^3 * (X + C d)^n
  have hP : P.natDegree = 3 + n := by
    unfold P
    rw [natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero _)) (pow_ne_zero _ (X_add_C_ne_zero _)),
      natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_add_C, mul_one, mul_one]
  have hlt : (C a * X).natDegree < P.natDegree := by
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [hP, natDegree_X]
    omega
  have hne : (P - C a * X).degree ≠ 0 := by
    intro h
    have he := natDegree_eq_of_degree_eq_some (n := 0) h
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hP] at he
    omega
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_root _ hne
  have e : (q + c)^3 * (q + d)^n = a * q := by
    simpa only [IsRoot.def, P, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C,
      sub_eq_zero] using hq
  refine ⟨q, ?_, e⟩
  have he := congrArg v e
  rw [map_mul, map_mul, map_pow, map_pow] at he
  have hub : v a * v q ≤ v q := mul_le_of_le_one_left zero_le ha
  rcases lt_trichotomy (v q) 1 with h | h | h
  · rw [v.map_add_eq_of_lt_right (h.trans_eq hc.symm),
      v.map_add_eq_of_lt_right (h.trans_eq hd.symm), hc, hd, one_pow, one_pow, one_mul] at he
    exact (h.not_ge (he.trans_le hub)).elim
  · exact h
  · rw [v.map_add_eq_of_lt_left (hc.trans_lt h), v.map_add_eq_of_lt_left (hd.trans_lt h),
      ← pow_add] at he
    have hgt : v q ^ 1 < v q ^ (3 + n) := pow_lt_pow_right₀ h (by omega)
    rw [pow_one, he] at hgt
    exact (hgt.not_ge hub).elim


variable [CharZero K]

/-- For 2 a unit use y² = x³ + tx² + x, with q = t² − 4.
When 2 is not a unit use y² + txy + y = x³, with q = t³ − 27. -/
theorem good_equation (v : Valuation K Γ) (j : K) (hj : v j ≤ 1) :
    ∃ M : WeierstrassCurve K, M.IsIntegral v.valuationSubring ∧
      v M.Δ = 1 ∧ M.c₄^3 = j * M.Δ := by
  by_cases h2 : v 2 = 1
  · have h4 : v 4 = 1 := by rw [show (4 : K) = 2^2 by norm_num, map_pow, h2, one_pow]
    have h16 : v 16 = 1 := by rw [show (16 : K) = 2^4 by norm_num, map_pow, h2, one_pow]
    have ha : v (j / 256) ≤ 1 := by
      rw [v.map_div, show (256 : K) = 2^8 by norm_num, map_pow, h2, one_pow, div_one]
      exact hj
    obtain ⟨q,hq,he⟩ := unit_root v 0 (map_one v) h4 ha
    rw [pow_zero, mul_one] at he
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q + 4) zero_lt_two
    have hint : v t ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg zero_le (show 2 ≠ 0 by decide), ← map_pow, ht]
      exact v.map_add_le hq.le h4.le
    let M : WeierstrassCurve K := ⟨0, t, 0, 1, 0⟩
    have hΔ : M.Δ = 16 * q := by
      change (twoModel t 1).Δ = 16 * q
      rw [two_discriminant, ht]
      ring
    have hc : M.c₄ = 16 * (q + 1) := by
      calc
        M.c₄ = 16 * (t^2 - 3) := by simp only [M, c₄, b₂, b₄]; ring
        _ = _ := by rw [ht]; ring
    refine ⟨M, ?_, ?_, ?_⟩
    · refine ⟨⟨⟨0, ⟨t, hint⟩, 0, 1, 0⟩, ?_⟩⟩
      ext <;> simp only [M, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
        map_zero, map_one]
      rfl
    · rw [hΔ, map_mul, h16, hq, one_mul]
    · rw [hc, hΔ, mul_pow, he]
      ring
  · have hlt : v 2 < 1 := lt_of_le_of_ne (by simpa using vnat v 2) h2
    have h3 : v 3 = 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num,
        v.map_add_eq_of_lt_right (hlt.trans_eq (map_one v).symm), map_one]
    have h27 : v 27 = 1 := by rw [show (27 : K) = 3^3 by norm_num, map_pow, h3, one_pow]
    obtain ⟨q,hq,he⟩ := unit_root v 1 h3 h27 hj
    rw [pow_one] at he
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q + 27) (n := 3) (by decide)
    have hint : v t ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg zero_le (show 3 ≠ 0 by decide), ← map_pow, ht]
      exact v.map_add_le hq.le h27.le
    let M : WeierstrassCurve K := ⟨t, 0, 1, 0, 0⟩
    have hΔ : M.Δ = q := by
      calc
        M.Δ = t^3 - 27 := by simp only [M, Δ, b₂, b₄, b₆, b₈]; ring
        _ = _ := by rw [ht]; ring
    have hc : M.c₄ = (q + 3) * t := by
      calc
        M.c₄ = (t^3 - 24) * t := by simp only [M, c₄, b₂, b₄]; ring
        _ = _ := by rw [ht]; ring
    refine ⟨M, ?_, ?_, ?_⟩
    · refine ⟨⟨⟨⟨t, hint⟩, 0, 1, 0, 0⟩, ?_⟩⟩
      ext <;> simp only [M, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
        map_zero, map_one]
      rfl
    · rw [hΔ, hq]
    · rw [hc, hΔ, mul_pow, ht, he]

#print axioms good_equation


/-- An integral j-invariant suffices for a good isomorphic model over the
algebraically closed field. The integral equation itself is elliptic. -/
theorem good_exists (v : Valuation K Γ) (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : v W.j ≤ 1) :
    ∃ (M : WeierstrassCurve K) (_ : M.IsElliptic) (_ : M.IsIntegral v.valuationSubring),
      v M.Δ = 1 ∧ (integralModel v.valuationSubring M).IsElliptic ∧ W.j = M.j ∧
      ∃ e : Isogeny W.toAffine M.toAffine, e.degree = 1 := by
  obtain ⟨M,hint,hΔ,hc⟩ := good_equation v W.j hj
  have hn : M.Δ ≠ 0 := v.ne_zero_iff.mp (by rw [hΔ]; exact one_ne_zero)
  have hell : M.IsElliptic := (isElliptic_iff M).mpr (isUnit_iff_ne_zero.mpr hn)
  have hgood : (integralModel v.valuationSubring M).IsElliptic := by
    rw [isElliptic_iff, (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one,
      integralModel_Δ_eq, hΔ]
  have heq : W.j = M.j := by
    rw [j_eq M, hc, mul_comm W.j, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  obtain ⟨C,hC⟩ := exists_variableChange_of_j_eq W M heq
  exact ⟨M, hell, hint, hΔ, hgood, heq, variableChangeIsogeny C hC,
    degree_variableChangeIsogeny C hC⟩

#print axioms good_exists


/-- Choose the good models simultaneously and conjugate the CM action,
preserving the tangent character, isogenies and ideal inclusions. -/
theorem integral_family {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K} {n : ℕ}
    (D : Family K F ρ) (hs : Canonical.SplitField n F) (v : Valuation K Γ) :
    ∃ D' : Family K F ρ, ∀ i, ∃ _ : (D'.W i).IsIntegral v.valuationSubring,
      v (D'.W i).Δ = 1 ∧ (integralModel v.valuationSubring (D'.W i)).IsElliptic ∧
      (D.W i).j = (D'.W i).j ∧
      ∃ φ : Isogeny (D.W i).toAffine (D'.W i).toAffine,
        φ.degree = 1 ∧ Intertwines (F := F) (D.action i) (D'.action i) φ := by
  choose M hell hint hm using fun i => good_exists v (D.W i) (bounded_j D hs v i)
  choose e he using fun i => (hm i).2.2.2
  obtain ⟨D',hW,hφ⟩ := D.transport M e he
  refine ⟨D', fun i => ?_⟩
  have hgood : ∀ (U : WeierstrassCurve K) [U.IsElliptic], U = M i →
      ∃ _ : U.IsIntegral v.valuationSubring, v U.Δ = 1 ∧
      (integralModel v.valuationSubring U).IsElliptic ∧ (D.W i).j = U.j := by
    rintro U _ rfl
    exact ⟨hint i, (hm i).1, (hm i).2.1, (hm i).2.2.1⟩
  obtain ⟨hi,hd,hg,hj⟩ := hgood _ (hW i)
  exact ⟨hi,hd,hg,hj,hφ i⟩

#print axioms integral_family

end PrimeTwists.Descent
