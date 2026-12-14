import SCLReal
import SCLSign
import SCLThreshold
import SILower

/-!
# Bounded order of stable cyclic subgroups of odd prime-power order

Use a real period lattice of the original short model. The doubled
generator has a logarithm on one of the two axes. Beyond their fixed
threshold the analytic upper bound and the arithmetic lower bound for
the discriminant of the same quotient are incompatible.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Elliptic.Specialize Complex
open scoped Classical ComplexConjugate WeierstrassCurve

/-- The order bound is uniform in the odd prime, the exponent and the
generator of the Galois-stable cyclic subgroup. -/
theorem stable_bound (E : ShortCurve) :
    ∃ K : ℕ, ∀ (p j : ℕ), p.Prime → p ≠ 2 → ∀ P : Tate.Points E.model,
      addOrderOf P = p^j →
      (∀ g : GQ, Tate.act E.model g P ∈ AddSubgroup.zmultiples P) → p^j ≤ K := by
  obtain ⟨L, hL, hc⟩ := real_lattice E
  obtain ⟨C, _, hC⟩ := lower_bound E
  obtain ⟨K, hK⟩ := two_axis_threshold L hc C
  refine ⟨K, ?_⟩
  intro p j hp hp₂ P ho hs
  by_contra! hlarge
  obtain ⟨s, hsign, hP⟩ := stable_cc_sign E hp hp₂ P ho hs
  obtain ⟨z, hz, hconj⟩ := real_log E L hL hc P
  obtain ⟨w, hw, hQ⟩ := project_log E L hL P s hsign hP z hz hconj
  have hodd : Odd (p^j) := (hp.odd_of_ne_two hp₂).pow
  have horder := order_double E P ho hodd
  have hlog := (log_order E L hL _ w hQ).trans horder
  obtain ⟨M, hle, hi, hm, hsmall⟩ := hK s hsign _ w hlarge hw hlog
  exact hsmall.not_ge (hC L M _ w _ hL hle hi hm hQ horder hodd (stable_double E P hs))

#print axioms stable_bound

end PrimeTwists.ShaProof
