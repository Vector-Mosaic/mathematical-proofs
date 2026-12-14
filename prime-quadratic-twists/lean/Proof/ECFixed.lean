import ECValues
import ECTwice

/-!
# The reduced image of a supersingular pair is fixed by Frobenius squared

The dual of the first relative Frobenius is the second one followed by
a degree-one isogeny. Their composite multiplies the generator by p.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Isogeny
open scoped Classical WeierstrassCurve
variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}

theorem Values.fixed (v : Values n s) (hc : p.Coprime n) (A : Pair s.field n) :
    s.F (s.F (v.atPair A.W A.T)) = v.atPair A.W A.T := by
  let φ := relativeFrobeniusIsogeny p A.W.toAffine
  have h : φ.degree = p := degree_relativeFrobeniusIsogeny _ _
  have hx := v.after φ.dual (twice (p := p) A.W A.ss) ((Hom.ofIsogeny φ).pointMap A.T)
  rw [pointMap_dual_pointMap, h, v.generator A.W A.T A.ht p hc] at hx
  rw [v.power A.W A.T]
  exact hx

def Values.small (v : Values n s) (hc : p.Coprime n) (A : Pair s.field n) : s.small :=
  ⟨v.atPair A.W A.T, v.fixed hc A⟩

#print axioms Values.fixed
end PrimeTwists.Elliptic
