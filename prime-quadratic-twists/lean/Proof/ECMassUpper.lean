import ECMassRank
import ECMassCoordinates
import ECMassPositive
import ECMassLattice
import ECMassVolume
import ECMassDifferential
import ECMassDivisor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An upper bound on the number of maps

In rank four the divisibility of the Gram determinant by p² gives a
volume at most 2π²/p, strictly below 22/p. In smaller rank the lattice
point count grows at most cubically. Both estimates count the zero map.
-/

namespace PrimeTwists.Elliptic.Mass

open Filter MeasureTheory Matrix
open scoped Topology Real

private theorem small_volume {p : ℕ} (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hp : (realGram A).PosDef) (hd : (p : ℤ)^2 ∣ A.det) :
    (p : ℝ) * volume.real (region A) < 22 := by
  have he : (realGram A).det = (A.det : ℝ) := by
    rw [realGram, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hpos : 0 < A.det := by
    have h := hp.det_pos
    rw [he] at h
    exact_mod_cast h
  have hs : (p : ℝ) ≤ √(realGram A).det := by
    apply Real.le_sqrt_of_sq_le
    rw [he]
    exact_mod_cast Int.le_of_dvd hpos hd
  have hπ : 2 * π^2 < 22 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hs' := Real.sqrt_pos.mpr hp.det_pos
  rw [volume_four A hp, ← mul_div_assoc, div_lt_iff₀ hs']
  calc
    _ ≤ √(realGram A).det * (2 * π^2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ < _ := by rw [mul_comm]; exact mul_lt_mul_of_pos_right hπ hs'

private theorem count_bound {p d : ℕ} (hd : d ≤ 4) (m : ℕ → ℕ) {v : ℝ}
    (ht : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)^d) atTop (𝓝 v))
    (hv : d = 4 → (p : ℝ) * v < 22) :
    ∀ᶠ n : ℕ in atTop, p * m n ≤ 22 * n^4 := by
  obtain ⟨C, hC, h4⟩ : ∃ C : ℕ, p * v < (C : ℝ) ∧ (d = 4 → C ≤ 22) := by
    by_cases hh : d = 4
    · exact ⟨22, by simpa using hv hh, fun _ => le_rfl⟩
    · obtain ⟨C, hC⟩ := exists_nat_gt ((p : ℝ) * v)
      exact ⟨C, hC, fun h => (hh h).elim⟩
  filter_upwards [(ht.const_mul (p : ℝ)).eventually_lt_const hC, eventually_gt_atTop C]
    with n h hn
  have hn' : 0 < n := by omega
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h
  have hm : p * m n ≤ C * n^d := by exact_mod_cast h.le
  refine hm.trans ?_
  rcases lt_or_eq_of_le hd with hlt | heq
  · calc
      _ ≤ n * n^d := Nat.mul_le_mul_right _ hn.le
      _ = n^(d+1) := (pow_succ' n d).symm
      _ ≤ n^4 := Nat.pow_le_pow_right hn' hlt
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  · rw [heq]
    exact Nat.mul_le_mul_right _ (h4 heq)

/-- For sufficiently large n, at most 22 n⁴/p maps have degree at most n². -/
theorem upper {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : 3 < p) (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] :
    ∀ᶠ n : ℕ in atTop, Finite (degreeBall W V n) ∧ p * Nat.card (degreeBall W V n) ≤ 22 * n^4 := by
  obtain ⟨d, hd, ⟨b⟩⟩ := rank_bound hp W V
  have hpos := positive (gram b) (gram_symm b) (gram_positive b)
  obtain ⟨hb, hm, hf⟩ := region_data (gram b) hpos
  obtain ⟨hfin, ht⟩ := ellipsoid_count (gram b) hb hm hf
  have hv : d = 4 → (p : ℝ) * volume.real (region (gram b)) < 22 := by
    rintro rfl
    exact small_volume (gram b) hpos (gram_dvd (gram b) (mod_p_rank W V b))
  filter_upwards [count_bound hd (fun n => Nat.card (Ellipsoid (gram b) n)) ht hv,
    eventually_gt_atTop 0] with n h hn
  have := hfin n hn
  refine ⟨Finite.of_injective (ball_equiv b n) (ball_equiv b n).injective, ?_⟩
  rwa [Nat.card_congr (ball_equiv b n)]

#print axioms upper
end PrimeTwists.Elliptic.Mass
