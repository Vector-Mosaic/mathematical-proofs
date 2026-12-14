import PrimeTwists.ClassPoint

/-!
# Selecting the component on the varying twist

For a Heegner pair $(D,d)$, the sum of class images transforms by a
genus character over the imaginary quadratic field. The difference
below kills the component on the fixed twist and acts by two on the
component on the varying twist. We use no division by two.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- The component on the varying twist, retaining the factor two. -/
def part (Y : ClassPoint B D d) : Tate.Points B.model :=
  Y.point - (Y.qD.χ cc : ℤ) • Tate.act B.model cc Y.point

end PrimeTwists.Varying
