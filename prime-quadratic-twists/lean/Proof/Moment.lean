import MDFirst
import MNRaw
import NLWindow
import MCCentral
import DATransfer
import MGCentral

/-!
# Split nonvanishing from elliptic modularity

We retain the local conditions at every prescribed prime. A squarefree
kernel with a nonzero value or derivative can be chosen different from one.
The one exceptional kernel contributes an analytic function times t² on
the diagonal. This is incompatible with divergence of the squared
Fourier coefficients of the original form.
-/

noncomputable section
namespace PrimeTwists.Moment
open Filter Metric
open scoped Classical Topology

variable {w : ShortCurve → ℤˣ} {E : ShortCurve} {M : ℕ} [NeZero M] {G : ℕ → ℂ → ℂ}

private theorem agree (hN : conductor E ∣ M) (h8 : 8 ∣ M) (hG : Completions E M (w E) G)
    {z : ℂ} (hz : 10 < z.re) (hz' : z.re ≤ 12) (t : ℂ) (ht : t ∈ ball (100:ℂ) 1) :
    firstSide E M G z t = secondSide E M z t := by
  have ht' : 70 < t.re := by
    have h := (le_trans (le_abs_self _) (Complex.abs_re_le_norm (100-t))).trans_lt
      (show ‖(100:ℂ)-t‖ < 1 by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp ht)
    norm_num at h
    linarith
  exact (first_raw hN h8 hG hz hz' ht').trans (raw_second E M h8 hz hz' ht')

theorem no_double_zeros (hmod : ModularInput conductor w)
    (hN : conductor E ∣ M) (h8 : 8 ∣ M) (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M)
    (hG : Completions E M (w E) G)
    (hv : ∀ b, active M b → b ≠ 1 → G b 0 = 0 ∧ deriv (G b) 0 = 0) : False := by
  obtain ⟨hz,hc,ht,hb,he⟩ := firstSide_strip hG
  obtain ⟨D,hD,hw⟩ := second_window hmod E M h8
  have hw' : ∀ z : ℂ, z.re = 12 → ∃ L : ℂ → ℂ,
      AnalyticOnNhd ℂ L windowT ∧ (∀ t ∈ windowT, ‖L t‖ ≤ D) ∧
      firstSide E M G z =ᶠ[𝓝 100] L := by
    intro z hz
    obtain ⟨L,hL,hbound,h⟩ := hw z hz
    refine ⟨L,hL,hbound,EventuallyEq.trans ?_ h⟩
    filter_upwards [ball_mem_nhds (100:ℂ) zero_lt_one] with t ht
    exact agree hN h8 hG (by linarith : 10 < z.re) hz.le t ht
  obtain ⟨b,C,hs,hid⟩ := interpolate (firstSide E M G) (w E) hz hc ht hb he ⟨D,hD,hw'⟩
  apply diagonal_impossible hmod E M hN hbig hs _ (central_diagonal hG hv hs hid)
  apply agree_diagonal E M h8 hs
  intro z hz hz' t ht
  exact (hid z (abs_le.mpr ⟨by linarith,hz'⟩) t ht).symm.trans (agree hN h8 hG hz hz' t ht)

private theorem modulus (N : ℕ) [NeZero N] (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (m : ℕ) : ∃ M : ℕ, M ≠ 0 ∧ 8 ∣ M ∧ N ∣ M ∧ T ⊆ M.primeFactors ∧
      ∀ p : ℕ, p.Prime → p ≤ m → p ∣ M := by
  let P := ∏ p ∈ T, p
  let M := (8 * N) * (P * Nat.factorial m)
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (ht p h).ne_zero)
  have hm : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (NeZero.ne N))
    (mul_ne_zero hp (Nat.factorial_ne_zero m))
  refine ⟨M,hm,(dvd_mul_right _ _).trans (dvd_mul_right _ _),
    (dvd_mul_left _ _).trans (dvd_mul_right _ _),?_,?_⟩
  · intro p h
    have hd : p ∣ P := Finset.dvd_prod_of_mem (fun q => q) h
    exact Nat.mem_primeFactors.mpr ⟨ht p h, hd.trans
      ((dvd_mul_right _ _).trans (dvd_mul_left _ _)), hm⟩
  · intro p h he
    exact (Nat.dvd_factorial h.pos he).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))

/-- The nonvanishing input for any prescribed finite splitting set. -/
theorem split_twist (hmod : ModularInput conductor w) : Seed.SplitNonvanishing conductor := by
  by_contra hf
  obtain ⟨E,T,ht,_,_,hno⟩ := counterexample hmod hf
  have : NeZero (conductor E) := (hmod E).choose
  obtain ⟨M,hm,h8,hN,hT,hbig⟩ := modulus (conductor E) T ht 10000
  have : NeZero M := ⟨hm⟩
  obtain ⟨G,hG,hvan⟩ := central_completions hmod E T hno M h8 hN hT
  exact no_double_zeros hmod hN h8 hbig hG hvan

theorem nonvanishing (h : EllipticModularity conductor) : Seed.SplitNonvanishing conductor := by
  obtain ⟨_,hw⟩ := h.signs
  exact split_twist hw.modular

#print axioms nonvanishing

end PrimeTwists.Moment
