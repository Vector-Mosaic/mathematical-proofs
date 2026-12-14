module

public import PrimeTwists.Ranks
public import PrimeTwists.RankinEuler
public import PrimeTwists.CMIdealWeights

@[expose] public section

/-!
# The height hypothesis in Rankin form

The external formula relates a derivative to the canonical height of
the actual algebraic point. Its coefficients use the very same character
of the ideal class group as the sum of CM points. The analytic function
is supplied to the formula, after proving its Dirichlet expansion.
-/

noncomputable section
namespace PrimeTwists.Rankin
open TauCeti CategoryTheory GenusInduction
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

def byIdeals (Y : ClassPoint B D d) (N : ℕ) : ArithmeticFunction ℤ :=
  squareCorr (correction N D d) *
    ⟨fun n => B.model.LFunction n * Y.reps.idealSum n, by simp⟩

theorem byIdeals_eq (Y : ClassPoint B D d) {N : ℕ} (H : HeegnerPair N D d) :
    byIdeals Y N = coefficients B Y.reps.K D d N := by
  unfold byIdeals coefficients
  congr 1
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [core_apply]
  exact congrArg (fun t => B.model.LFunction n * t) (Y.reps.idealSum_eq H.cop n hn)

/-- Gross–Zagier for a genus character, up to a nonzero scalar.
The series sums the actual character over the ideal classes at each norm. -/
def HeightFormula (N : ShortCurve → ℕ) (C : CMCollection) : Prop :=
  ∀ (B : ShortCurve) (D d : ℤ), HeegnerPair (N B) D d →
    ∀ Y : ClassPoint B D d, C B D d Y →
    GenusUnramified Y.qD Y.qd →
    Function.Surjective (Y.qD.χ.comp (Y.qD.mul Y.qd).χ.ker.subtype) →
    Nonempty (Rep.ind (subgroup Y.qD Y.qd).subtype (Rep.of (common Y.qD Y.qd)) ≅
      Rep.of (diagonal Y.qD Y.qd)) →
    ∀ f, Series (byIdeals Y (N B)) f → Y.height.HeightIdentity (deriv f 1)

theorem HeightFormula.grossZagier {N : ShortCurve → ℕ} {C : CMCollection}
    {w : ShortCurve → ℤˣ} (h : HeightFormula N C) (hm : ClassicalModularity N w)
    (hN : ∀ B, N B = Ideal.absNorm (B.model.algorithmicConductor ℤ))
    (L : ShortCurve → ℂ → ℂ) (hL : ∀ E, Continues E (L E)) : GrossZagier N C L := by
  intro B D d hD hd H Y hY hχ hκ hI
  refine h B D d H Y hY hχ hκ hI _ ?_
  rw [byIdeals_eq Y H, factorization hm B (hN B) H hD hd Y.reps.K Y.reps.dim Y.reps.discr]
  exact product_series B hD hd L hL

#print axioms byIdeals_eq
#print axioms HeightFormula.grossZagier
end PrimeTwists.Rankin
