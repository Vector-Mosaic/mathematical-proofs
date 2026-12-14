import Moment
import LocalRecurrence
import PrimeCoefficients
import CommonImages
import ZeroOnly

/-!
# From the curve's prime traces to the common inputs

The modularity hypothesis specifies only the eigenvalues at primes,
including the bad primes. All positive Fourier coefficients, analytic
continuation and root-number comparisons are deduced in the project.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti
open scoped Classical WeierstrassCurve

/-- The exact level form of elliptic modularity over the rationals. -/
def PrimeModularity : Prop :=
  ∀ E : ShortCurve, ∃ (_ : NeZero (conductor E)) (g : Newform (conductor E) 2),
    g.χ = 1 ∧ ∀ (p : ℕ) (hp : p.Prime),
      fourier g p = ((primeReduction E p hp).frobeniusTrace : ℂ)

theorem modularity (h : PrimeModularity) : EllipticModularity conductor := by
  intro E
  obtain ⟨hn,g,hg,hq⟩ := h E
  exact ⟨hn, g, hg, all_coefficients g hg E rfl
    (fun p hp => by rw [curve_prime E p hp, hq p hp]) (curve_recurrence E)⟩

/-- The same three hypotheses on a single system of images serve all
the analytic applications below. -/
theorem together {τ : Types} {X : Images} (newform : PrimeModularity)
    (split : FrobeniusLaw X) (inert : ReductionLaw τ X) (gz : DerivativeLaw X) :
    EllipticModularity conductor ∧ Seed.SplitNonvanishing conductor ∧
    ∃ C : CMCollection, ReductionInput conductor C ∧ Varying.Reversible C ∧
      Rankin.HeightFormula conductor C :=
  ⟨modularity newform, Moment.nonvanishing (modularity newform),
    common_images split inert gz⟩

#print axioms modularity
#print axioms together
end PrimeTwists.Canonical
