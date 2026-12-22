import Mathlib

/-!
# Algebra of the reciprocal charts

Coordinates are local at a pair of singular flags. No finite field
point-counting theorem is used in these identities. In the chart where
all four coordinates differ the complementary pair matrix is

        0 e a b
        e 0 c d
        a c 0 f
        b d f 0 .

The first two slots are numbered 1 and 2 here. The corresponding
flattening of the pair-only tensor has entries e, f in opposite corners
and middle block (a,b;c,d).
-/

namespace TwoMarked.Incidence.Algebra

variable {K : Type*} [Field K]

def ker (e f a b c d x y z w : K) : Prop :=
  e*y+a*z+b*w = 0 ∧ e*x+c*z+d*w = 0 ∧
  a*x+c*y+f*w = 0 ∧ b*x+d*y+f*z = 0

/-- Two varying slots. The two linear equations come from the transverse
singularity tests. A nonzero solution forces the opposite rows to be
dependent modulo the one free column. -/
theorem two_slots {a b c d s t : K}
    (hs : s ≠ 0) (h₁ : a*s+b*t = 0) (h₂ : c*s+d*t = 0) :
    a*d = b*c := by
  apply mul_right_cancel₀ hs
  linear_combination d*h₁ - b*h₂

/-- A third point differing in only one slot followed by a fourth
varying in that slot's complement forces both transverse forms to vanish.
The fixed transverse directions are then dead. -/
theorem two_plane {a b c d s x y : K}
    (hs : s ≠ 0) (hy : y ≠ 0) (h₁ : a*s+b*0 = 0) (h₂ : c*s+d*0 = 0)
    (h₃ : a*x+b*y = 0) (h₄ : c*x+d*y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [mul_zero,add_zero] at h₁ h₂
  obtain rfl := (mul_eq_zero.mp h₁).resolve_right hs
  obtain rfl := (mul_eq_zero.mp h₂).resolve_right hs
  simp only [zero_mul,zero_add] at h₃ h₄
  exact ⟨rfl,(mul_eq_zero.mp h₃).resolve_right hy,rfl,(mul_eq_zero.mp h₄).resolve_right hy⟩

theorem four_line {e f a b c d s t : K} (hs : s ≠ 0)
    (hz : ker e f a b c d 0 0 s t) : f = 0 ∧ a*d = b*c := by
  unfold ker at hz
  simp only [mul_zero, zero_add] at hz
  exact ⟨(mul_eq_zero.mp hz.2.2.2).resolve_right hs,two_slots hs hz.1 hz.2.1⟩

/-- A nonzero kernel vector with support three forces the graph on the
three supported indices to have no edges. Equivalently all surviving
pair coefficients avoid the missing index, giving a dead direction. -/
theorem three_dead {e f a b c d x y z : K} (h2 : (2:K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ker e f a b c d x y z 0) : e = 0 ∧ a = 0 ∧ c = 0 := by
  unfold ker at h
  simp only [mul_zero, add_zero] at h
  obtain ⟨h₁,h₂,h₃,_⟩ := h
  have he : e = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h2 hx) hy)
    linear_combination x*h₁ + y*h₂ - z*h₃
  rw [he,zero_mul,zero_add] at h₁ h₂
  exact ⟨he,(mul_eq_zero.mp h₁).resolve_right hz,(mul_eq_zero.mp h₂).resolve_right hz⟩

/-- The reciprocal plane witness. Two differing coordinates s,t and a
further variation in x force a product of disjoint bilinears. The last
hypothesis rules out a dead direction at the opposite vertex. -/
theorem four_plane {e f a b c d s t x y z w : K} (h2 : (2:K) ≠ 0)
    (hs : s ≠ 0) (hx : x ≠ 0) (hu : ker e f a b c d 0 0 s t)
    (hv : ker e f a b c d x y z w)
    (hlive : ¬ (a = 0 ∧ b = 0 ∧ f = 0)) :
    e = 0 ∧ f = 0 ∧ a*d = b*c := by
  obtain ⟨hf,hd⟩ := four_line hs hu
  unfold ker at hv
  rw [hf] at hv
  simp only [zero_mul,add_zero] at hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv
  have hy : y ≠ 0 := by
    intro he
    rw [he,mul_zero,add_zero] at h₃ h₄
    exact hlive ⟨(mul_eq_zero.mp h₃).resolve_right hx,(mul_eq_zero.mp h₄).resolve_right hx,hf⟩
  refine ⟨?_,hf,hd⟩
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h2 hx) hy)
  linear_combination x*h₁ + y*h₂ - z*h₃ - w*h₄

/-- Explicit factorization of the four surviving terms. The coefficient
matrix is a nonzero rank-one 2-by-2 block. -/
theorem split_bilinear {a b c d : K} (had : a*d = b*c) :
    ∃ A B C D : K, ∀ x y z w : K, a*x*z+b*x*w+c*y*z+d*y*w =
        (A*x+B*y)*(C*z+D*w) := by
  by_cases ha : a = 0
  · subst a
    rw [zero_mul] at had
    rcases mul_eq_zero.mp had.symm with hb|hc
    · subst b
      exact ⟨0,1,c,d,by intros; ring⟩
    · subst c
      exact ⟨b,d,0,1,by intros; ring⟩
  refine ⟨a,c,1,b/a,?_⟩
  intro x y z w
  field_simp
  linear_combination y*w*had

/-- Rescale four nonzero reciprocal directions to 1. The row equations
force equality on opposite edges, plus one relation between the pairs. -/
theorem scaled_edges {e f a b c d x y z w : K} (h2 : (2:K) ≠ 0)
    (h : ker e f a b c d x y z w) :
    e*x*y = f*z*w ∧ a*x*z = d*y*w ∧ b*x*w = c*y*z ∧
      e*x*y + a*x*z + b*x*w = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ h2
    linear_combination x*h₁ + y*h₂ - z*h₃ - w*h₄
  · apply mul_left_cancel₀ h2
    linear_combination x*h₁ - y*h₂ + z*h₃ - w*h₄
  · apply mul_left_cancel₀ h2
    linear_combination x*h₁ - y*h₂ - z*h₃ + w*h₄
  · linear_combination x*h₁

/-- If the third point differs in every slot from both known singular
flags, either the Gram defect has rank at most one at a nonzero shift
or every pair product vanishes. -/
theorem gram_minor {e f a b c d x y z w : K} (h2 : (2:K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ker e f a b c d x y z w) :
    4*a*b*c*d = (e*f - a*d - b*c)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scaled_edges h2 h
  have main (E F A B C D : K) (he : E = F) (ha : A = D) (hb : B = C)
      (hs : E + A + B = 0) : 4*A*B*C*D = (E*F - A*D - B*C)^2 := by
    subst F D C
    rw [show E = -A-B by linear_combination hs]
    ring
  have h' := main _ _ _ _ _ _ h₁ h₂ h₃ h₄
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero hz hw)))
  linear_combination h'

end TwoMarked.Incidence.Algebra

#print axioms TwoMarked.Incidence.Algebra.four_plane
#print axioms TwoMarked.Incidence.Algebra.gram_minor

