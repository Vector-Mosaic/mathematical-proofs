module

public import PrimeTwists.Silverman
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# Opposite signs and the derivative of the product

The primitive series is in the arithmetic normalization with center 1.
Continuation and a functional equation are explicit inputs. Given these,
the local product calculation in §2 requires only the analytic order of the
fixed factor and the root number of the varying factor.
-/

namespace PrimeTwists

open scoped Topology

/-- Entire continuation of the primitive Dirichlet series of a rational elliptic
curve. The right half-plane carries an actual sum of Mathlib's coefficients. -/
def Continues (E : ShortCurve) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Set.univ ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    LSeriesHasSum (fun n => (E.model.LFunction n : ℂ)) s (f s)

theorem Continues.analyticAt {E : ShortCurve} {f : ℂ → ℂ}
    (hf : Continues E f) (s : ℂ) : AnalyticAt ℂ f s :=
  hf.1 s (Set.mem_univ s)

/-- In the given half-plane the original series is summable and equals the continuation. -/
theorem Continues.right_half_plane {E : ShortCurve} {f : ℂ → ℂ} (hf : Continues E f) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      LSeriesSummable (fun n => (E.model.LFunction n : ℂ)) s ∧ E.model.LSeries s = f s := by
  obtain ⟨σ, hσ⟩ := hf.2
  exact ⟨σ, fun s hs => LSeriesHasSum_iff.mp (hσ s hs)⟩

/-- The two half-planes may have different abscissae. Use the identity theorem
on the connected complex plane starting from their open intersection. -/
theorem Continues.unique {E : ShortCurve} {f g : ℂ → ℂ}
    (hf : Continues E f) (hg : Continues E g) : f = g := by
  obtain ⟨σ, hσ⟩ := hf.right_half_plane
  obtain ⟨τ, hτ⟩ := hg.right_half_plane
  let z : ℂ := ↑(max σ τ + 1)
  have hz : max σ τ < z.re := by simp [z]
  apply hf.1.eq_of_eventuallyEq hg.1 (z₀ := z)
  have hU : {s : ℂ | max σ τ < s.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  filter_upwards [hU] with s hs
  exact (hσ s ((le_max_left σ τ).trans_lt hs)).2.symm.trans
    (hτ s ((le_max_right σ τ).trans_lt hs)).2

/-- The completion divided by its constant scale at the center. We use this
formula in the open strip 0 < Re(s) < 2, away from the poles of Gamma. -/
noncomputable def completedL (N : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ (s - 1) * Complex.Gamma s * f s

theorem completedL_one (N : ℕ) (f : ℂ → ℂ) : completedL N f 1 = f 1 := by
  simp [completedL, Complex.Gamma_one]

/-- The portion of the weight-two functional equation used in the pairing. -/
def FunctionalEquation (f : ℂ → ℂ) (N : ℕ) (w : ℤˣ) : Prop :=
  0 < N ∧ ∀ s : ℂ, 0 < s.re → s.re < 2 →
    completedL N f s = ((w : ℤ) : ℂ) * completedL N f (2 - s)

/-- Negative sign forces the central value itself to vanish. -/
theorem FunctionalEquation.center_zero {f : ℂ → ℂ} {N : ℕ} {w : ℤˣ}
    (h : FunctionalEquation f N w) (hj : minimumRank (w : ℤ) = 1) : f 1 = 0 := by
  have hw : w = -1 := (Int.units_eq_one_or w).resolve_left (by
    rintro rfl
    norm_num [minimumRank] at hj)
  have hc := h.2 1 (by norm_num) (by norm_num)
  apply CharZero.eq_neg_self_iff.mp
  simpa [hw, show (2 : ℂ) - 1 = 1 by norm_num, completedL_one] using hc

/-- Order one is equivalent to a simple zero, using the extended natural
analytic order so that a locally zero function never counts as order zero. -/
theorem simple_zero_iff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) :
    analyticOrderAt f 1 = 1 ↔ f 1 = 0 ∧ deriv f 1 ≠ 0 := by
  simpa using (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf (n := 1))

/-- The fixed factor d has minimal order for the opposite sign. For j = 1
the varying factor f has the forced zero at the center. -/
theorem paired_derivative (f d : ℂ → ℂ) (j : ℕ) (hj : j ≤ 1)
    (hf : AnalyticAt ℂ f 1) (hd : AnalyticAt ℂ d 1) (hf0 : j = 1 → f 1 = 0)
    (hdmin : analyticOrderAt d 1 = ↑(1 - j)) :
    deriv (fun s => d s * f s) 1 ≠ 0 ↔ analyticOrderAt f 1 = ↑j := by
  rw [deriv_fun_mul hd.differentiableAt hf.differentiableAt]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · have hd1 := (simple_zero_iff hd).mp (by simpa using hdmin)
    simp [hd1.1, hd1.2, hf.analyticOrderAt_eq_zero]
  · have hd0 := hd.analyticOrderAt_eq_zero.mp (by simpa using hdmin)
    simp [hf0 rfl, hd0, simple_zero_iff hf]

/-- The pairing criterion applied to two entire continuations, with the
forced central zero deduced from the functional equation of f. -/
theorem Continues.paired_derivative {E D : ShortCurve} {f d : ℂ → ℂ} {N : ℕ} {w : ℤˣ}
    (hf : Continues E f) (hd : Continues D d) (hFE : FunctionalEquation f N w)
    (hdmin : analyticOrderAt d 1 = ↑(minimumRank (-(w : ℤ)))) :
    deriv (fun s => d s * f s) 1 ≠ 0 ↔ analyticOrderAt f 1 = ↑(minimumRank (w : ℤ)) := by
  have hflip : minimumRank (-(w : ℤ)) = 1 - minimumRank (w : ℤ) := by
    rcases Int.units_eq_one_or w with hw | hw <;> norm_num [hw, minimumRank]
  rw [hflip] at hdmin
  exact PrimeTwists.paired_derivative f d _ (by unfold minimumRank; split <;> decide)
    (hf.analyticAt 1) (hd.analyticAt 1) hFE.center_zero hdmin

#print axioms Continues.analyticAt
#print axioms Continues.right_half_plane
#print axioms Continues.unique
#print axioms completedL_one
#print axioms FunctionalEquation.center_zero
#print axioms simple_zero_iff
#print axioms paired_derivative
#print axioms Continues.paired_derivative

end PrimeTwists
