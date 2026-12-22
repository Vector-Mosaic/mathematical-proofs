import OrbitPair
import GlueGroup
import TwoMarked

/-! The entire smooth geometric fibre is one orbit.
We get separability directly from nonsingularity of the affine curve. -/
open Matrix hiding J
open Polynomial
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

def weier (a b r s : K) : WeierstrassCurve K :=
  let h := -r-s
  ⟨a,0,b,r*s + r*h + s*h,-(r*s*h)⟩

theorem equation_iff_curve (a b r s x y : K) :
    (weier a b r s).toAffine.Equation x y ↔ curve a b r s x y := by
  rw [WeierstrassCurve.Affine.equation_iff',curve,← sub_eq_zero (a := y^2+(a*x+b)*y)]
  dsimp [weier,WeierstrassCurve.toAffine]
  ring_nf

variable [CharZero K]

theorem quartic_regular (a b r s z : K) (hd : (weier a b r s).Δ ≠ 0)
    (hz : (quartic a b r s).eval z = 0) :
    (derivative (quartic a b r s)).eval z ≠ 0 := by
  intro h'
  let x := (z^2-a*z-r)/2
  let y := -z*(x-r)
  simp only [quartic,map_add,map_sub,derivative_mul,derivative_C] at h'
  simp [quartic] at hz
  simp at h'
  have he : (weier a b r s).toAffine.Equation x y := by
    rw [equation_iff_curve,curve]
    dsimp [x,y]
    linear_combination ((z^2-a*z-r)/2-r) * hz / 4
  have hn := ((weier a b r s).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp he
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hn
  rcases hn.2 with h | h
  · apply h
    dsimp [weier,WeierstrassCurve.toAffine,x,y]
    linear_combination (hz - z * h') / 4
  · apply h
    dsimp [weier,WeierstrassCurve.toAffine,x,y]
    linear_combination -h' / 4

variable [IsAlgClosed K]

theorem quartic_separable (a b r s : K) (hd : (weier a b r s).Δ ≠ 0) :
    (quartic a b r s).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro z
  exact or_iff_not_imp_left.mpr fun hz => quartic_regular a b r s z hd (not_ne_iff.mp hz)

/-- Match in the original four-slot action, retaining the product-one condition. -/
theorem geometric_classification {B D : Mat K} (hb : B.det ≠ 0)
    (hs : (gram B).charpoly.Separable) :
    label B = label D ↔ ∃ g : G K, g • B = D := by
  constructor
  · intro h
    obtain ⟨L,R,hl,hr,he⟩ := geometric_match h hb hs
    obtain ⟨A,C,h₁,rfl⟩ := pair_of_special hl
    obtain ⟨E,F,h₂,rfl⟩ := pair_of_special hr
    exact ⟨project ⟨![A,C,E,F],by simp [factor,h₁,h₂]⟩,he⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨g,rfl⟩ := project_surjective g
    exact (label_invariant g.property B).symm

theorem smooth_fiber {B : Mat K} {a b r s : K} (hd : (weier a b r s).Δ ≠ 0)
    (hr : r + 2*s ≠ 0) :
    label B = (a,b,r,s) ↔ ∃ g : G K, g • B0 a b r s = B := by
  have hb : (B0 a b r s).det ≠ 0 := by rw [det_B0]; exact hr
  have hs : (gram (B0 a b r s)).charpoly.Separable := by
    rw [char_B0]
    exact quartic_separable a b r s hd
  rw [← geometric_classification hb hs, label_B0, eq_comm]

end TwoMarked.Orbit
