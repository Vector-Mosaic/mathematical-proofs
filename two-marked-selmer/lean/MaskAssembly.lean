import MaskUpper
import MaskLower
import MaskRanges

/-!
# From a single lattice estimate to the exact mean

Both sieves use actual integral and rational orbits. The unrestricted
one supplies an upper bound without a moving-prime limit. Each strict
sieve gives the lower bound on a residue class admitting witnesses.
-/

namespace TwoMarked

theorem average_of_incidence {K : ℝ} (hK : 559872 ≤ K) (hs : Moving.FlagSupports K) :
    ExactAverage :=
  synthesis Mask.upper_inputs.some Mask.lower_inputs
    (fun _ _ _ hu => Mask.ranges_of_flags hu hK hs)

#print axioms average_of_incidence

end TwoMarked
