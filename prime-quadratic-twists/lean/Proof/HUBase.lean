import PrimeTwists.Tate
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A complex realization of sequences of algebraic numbers

The ring homomorphism below evaluates coefficients. Its kernel identifies
exactly the sequences that vanish along the chosen ultrafilter.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Filter
open scoped Classical WeierstrassCurve

abbrev Ω : Filter ℕ := Filter.hyperfilter ℕ

structure Eval where
  e : (ℕ → Tate.K) →+* ℂ
  onto : Function.Surjective e
  vanishes : ∀ a, e a = 0 ↔ ∀ᶠ i in Ω, a i = 0

namespace Eval

theorem eq (L : Eval) (a b : ℕ → Tate.K) : L.e a = L.e b ↔ ∀ᶠ i in Ω, a i = b i := by
  rw [← sub_eq_zero, ← map_sub, L.vanishes]
  simp only [Pi.sub_apply, sub_eq_zero]

def curve (L : Eval) (W : ℕ → WeierstrassCurve Tate.K) : WeierstrassCurve ℂ :=
  ⟨L.e fun i => (W i).a₁, L.e fun i => (W i).a₂, L.e fun i => (W i).a₃,
    L.e fun i => (W i).a₄, L.e fun i => (W i).a₆⟩

/-- Coordinatewise comparison, including the flag for the origin. -/
def Rel (L : Eval) {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
    (P : ∀ i, (W i).toAffine.Point) (Q : V.toAffine.Point) : Prop :=
  L.curve W = V ∧ (Q = 0 ↔ ∀ᶠ i in Ω, P i = 0) ∧
    L.e (fun i => (P i).xCoord) = Q.xCoord ∧ L.e (fun i => (P i).yCoord) = Q.yCoord

end Eval
end PrimeTwists.Hecke
