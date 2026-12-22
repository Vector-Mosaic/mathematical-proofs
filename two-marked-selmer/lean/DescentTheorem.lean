import DescentUpper
import DescentRational
import DescentMarkedOrbit
import DescentFree
import ObstructionPlaces

/-!
# Arithmetic orbit formulas for a single label

There is no assumption about covering classes, the image of restriction,
multiplicities, or densities in the statements below. The orbit counts
are counts of rational orbits, before passing to integral representatives.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label}

section AllPlaces
variable (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)

def selmerOrbits : Sel₂ x ≃ solubleOrbits x :=
  solubleEquivalence hd hr (Obstruction.localCondition hd hr) (coverCriterion hd)

include hd hr in
theorem selmer_orbit_count : order x = Nat.card (solubleOrbits x) :=
  Nat.card_congr (selmerOrbits hd hr)

include hd hr in
theorem upper_orbit_count : order x ≤ 4 + Nat.card (Mask.source 0 x) :=
  upper_count hd hr (Obstruction.localCondition hd hr) (coverCriterion hd)

include hd hr in
theorem finite_source (q : ℕ) : Finite (Mask.source q x) :=
  source_finite hd hr (Obstruction.localCondition hd hr) (coverCriterion hd) q

end AllPlaces

section Split
variable {p : ℕ} [Fact p.Prime] (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)

theorem split_local : (splitStabilizer hp hx).localCondition :=
  Obstruction.localCondition _ _

def strictOrbits : StrictNonzero hp hx ≃ Mask.source p x :=
  strictEquivalence hp hx (split_local hp hx) (coverCriterion (split_smooth hp hx))

theorem strictOrbits_apply (t : StrictNonzero hp hx) :
    (strictOrbits hp hx t).val = (splitStabilizer hp hx).orbitEmbedding
      (split_local hp hx) t.val.val := rfl

def quotientOrbits : MarkedNonzero hp hx ≃ Mask.source p x :=
  markedOrbits hp hx (split_local hp hx)

theorem quotientOrbits_apply (t : StrictNonzero hp hx) :
    quotientOrbits hp hx (strictToMarked hp hx t) = strictOrbits hp hx t :=
  Subtype.ext (markedOrbits_apply hp hx (split_local hp hx) t)

include hp hx in
theorem strict_orbit_count :
    TwoMarked.strict order x = (Nat.card (Mask.source p x) : ℝ) :=
  strict_count hp hx (split_local hp hx) (coverCriterion (split_smooth hp hx))

end Split

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.selmerOrbits
#print axioms TwoMarked.Selmer.Descent.selmer_orbit_count
#print axioms TwoMarked.Selmer.Descent.upper_orbit_count
#print axioms TwoMarked.Selmer.Descent.finite_source
#print axioms TwoMarked.Selmer.Descent.strict_orbit_count
#print axioms TwoMarked.Selmer.Descent.quotientOrbits
#print axioms TwoMarked.Selmer.Descent.quotientOrbits_apply
