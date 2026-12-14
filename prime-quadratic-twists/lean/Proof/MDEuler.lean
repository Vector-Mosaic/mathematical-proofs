import MDLocal
import MWFactors
import MSProduct
import MEProduct

/-!
# The corrected elliptic series

Multiply the base twist by its square-part Euler product on the domain
of absolute convergence. This computation uses no nonvanishing assumption
on an infinite product.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical
open Filter

variable (E : ShortCurve) (M b : ℕ) [NeZero M] {p r : ℕ} {z t : ℂ}

private theorem num_ne_zero (hp : p.Prime) (hz : 10 < z.re) (ht : 70 < t.re) :
    numerator E b p z t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (numerator_large E b hp hz ht))

theorem restore_factor (h8 : 8 ∣ M) (hb : active M b) (hr : r ≠ 0)
    (hc : r.Coprime M) (hz : 10 < z.re) (ht : 70 < t.re) :
    nSum E M b r z t = nSum E M b 1 z t * radicalRatio E b r z t := by
  have h := hasProd_nSum E M b r h8 hb hr hz ht
  have h₁ := hasProd_nSum E M b 1 h8 hb one_ne_zero hz ht
  refine HasProd.unique h ((h₁.mul (ratio_prod E b hr z t)).congr_fun ?_)
  rintro ⟨p,hp⟩
  dsimp
  rw [mul_one]
  by_cases hpr : p ∣ r
  · have hpm : ¬ p ∣ M := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpr)
    rw [ite_eq_left (dvd_mul_of_dvd_right hpr M), ite_eq_left hpr, ite_eq_right hpm, ratio]
    have hD := twistDenom_nonzero E b hp hz
    have hU := num_ne_zero E b hp hz ht
    field_simp
  · simp only [hp.dvd_mul, hpr, or_false, ite_false, mul_one]

private theorem combine_local (D N Y P : ℂ) (hN : N ≠ 0) (hY : 1-Y ≠ 0)
    (he : N*(1-Y)+D*Y = P) :
    N*D⁻¹ * (1 + D/N*Y*(1-Y)⁻¹) = D⁻¹ * (1-Y)⁻¹ * P := by
  rw [← he]
  have h : N * (1+D/N*Y*(1-Y)⁻¹) = (1-Y)⁻¹ * (N*(1-Y)+D*Y) := by
    field_simp
  rw [mul_comm N, mul_assoc D⁻¹ N, h, mul_assoc]

omit [NeZero M] in
theorem combine_factors (hN : conductor E ∣ M) (hp : p.Prime)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    (if p ∣ M*1 then 1 else numerator E b p z t * (twistDenom E b p z)⁻¹) *
      (∑' j : ℕ, rPart E M b z t (p^j)) =
      (if p ∣ M then 1 else (twistDenom E b p z)⁻¹) *
        (if p ∣ M then 1 else (1-(p:ℂ)^(-(shift z t)))⁻¹) *
        (if p ∣ M*b then 1 else symFactor E b p z t) := by
  simp only [mul_one, hp.dvd_mul]
  by_cases hpm : p ∣ M
  · simp [rPart_at_omitted E M b hp hpm, hpm]
  simp only [rPart_at_good E M b hp hpm hz' ht, hpm, false_or, ite_false, ratio]
  apply combine_local _ _ _ _ (num_ne_zero E b hp hz ht) _ (local_symmetry E b hp
    (fun hd => hpm (hd.trans hN)) z ht)
  intro h
  have hh := shift_small hp hz' ht
  rw [← sub_eq_zero.mp h, norm_one] at hh
  exact (lt_irrefl _) hh

theorem complete_factors (hN : conductor E ∣ M) (h8 : 8 ∣ M) (hb : active M b)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    nSum E M b 1 z t * (∑' r, rPart E M b z t r) =
      omitEuler E M z * twistSeries E b z *
        zetaAway M (shift z t) * symProduct E M b z t := by
  have ha := (hasProd_nSum E M b 1 h8 hb one_ne_zero hz ht).mul
    (rPart_product E M b hz hz' ht)
  have hs := symRegion_large (z := z) (t := t) (abs_le.mpr ⟨by linarith, hz'⟩) ht
  have hf := ((hasProd_twistSeries E M b h8 hb hz).mul
    (hasProd_zetaAway M (shift_large hz' ht))).mul (hasProd_symProduct E M b hs)
  exact HasProd.unique ha (hf.congr_fun fun p => combine_factors E M b hN p.property hz hz' ht)

#print axioms complete_factors

end PrimeTwists.Moment
