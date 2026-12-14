import SinglePair
import DerivativeBound

/-!
# An analytic justification of the genus rank bound valid also for CM

Use a common system of class images, the criterion for a nonzero
derivative and the low-rank theorem. This implication uses no theorem
that produces a nonvanishing twist.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Varying
open scoped Classical WeierstrassCurve

theorem bound_of_derivative {X : Images} (modular : PrimeModularity)
    (split : FrobeniusLaw X) (gz : DerivativeLaw X) (low : RankZeroOne)
    (B : ShortCurve) : GenusBound B X := by
  let a := artin split
  intro D d S hy qD qd
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast qD.nonzero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast qd.nonzero
  rw [← rank_pair_eq B hD hd (S.h.imag.trans (by decide)) qD qd]
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  have he : S.value X = (Z.toClass (a B)).point := (S.value_eq R X).trans Z.h
  rw [he] at hy
  exact derivative_bound modular a gz low B D d S.h _ ⟨S,R,Z,a B,rfl⟩ hy hD hd

#print axioms bound_of_derivative
end PrimeTwists.Canonical
