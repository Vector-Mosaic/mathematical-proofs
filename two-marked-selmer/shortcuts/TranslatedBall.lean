import Mathlib

/-!
# From a height interval to a spherical code

The geometric supplement, §D. The squared norm represents canonical
height on the real Mordell–Weil space. No division in a group of rational
points is involved. The input separation is that of the partition in the
paper. The statements stop before applying the spherical code bound.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace TranslatedBall

variable {E : Type*} [NormedAddCommGroup E]
variable {B L : ℝ}

section Translation
variable [InnerProductSpace ℝ E]
variable {P Q W : E}

/-- Translate the partners by half the retained vector. -/
def shift (P Q : E) := Q + (1/2 : ℝ) • P

theorem difference (P Q R : E) : shift P Q - shift P R = Q - R :=
  add_sub_add_right_eq_sub _ _ _

theorem centre (sum : P + Q + W = 0) :
    ‖shift P Q‖ ^ 2 = (‖Q‖ ^ 2 + ‖W‖ ^ 2)/2 - ‖P‖ ^ 2/4 := by
  have hw : -(Q + P) = W := neg_eq_of_add_eq_zero_right (by rwa [add_comm Q P])
  rw [← hw, norm_neg, shift, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem radius (sum : P + Q + W = 0) (hp : ‖Q‖ ^ 2 ≤ ‖P‖ ^ 2)
    (hw : ‖W‖ ^ 2 ≤ ‖Q‖ ^ 2) :
    ‖shift P Q‖ ^ 2 ≤ 3/4 * ‖Q‖ ^ 2 := by
  rw [centre sum]
  linarith

end Translation

/-- Add one coordinate. Here B denotes the squared radius. -/
def extend (B : ℝ) (x : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (x, Real.sqrt (B - ‖x‖ ^ 2))

lemma extend_norm {x : E} (hx : ‖x‖ ^ 2 ≤ B) : ‖extend B x‖ ^ 2 = B := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖Real.sqrt (B - ‖x‖ ^ 2)‖ ^ 2 = B
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hx)]
  ring

lemma extend_gap (B : ℝ) (x y : E) :
    ‖x - y‖ ^ 2 ≤ ‖extend B x - extend B y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [InnerProductSpace ℝ E]

theorem dimension (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The explicit map to the unit sphere. -/
def sphere (B : ℝ) (x : E) := (Real.sqrt B)⁻¹ • extend B x

theorem injective (hb : 0 < B) : Function.Injective (sphere (E := E) B) := by
  intro x y h
  have e : extend B x = extend B y :=
    smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr hb).ne') h
  exact congrArg WithLp.fst e

theorem unit_norm (hb : 0 < B) {x : E} (hx : ‖x‖ ^ 2 ≤ B) : ‖sphere B x‖ = 1 := by
  have h : Real.sqrt B = ‖extend B x‖ :=
    (congrArg Real.sqrt (extend_norm hx).symm).trans (Real.sqrt_sq (norm_nonneg _))
  rw [sphere, norm_smul_of_nonneg (by positivity), ← h, inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne']

theorem inner_le (hb : 0 < B) {x y : E} (hx : ‖x‖ ^ 2 ≤ B) (hy : ‖y‖ ^ 2 ≤ B) :
    ⟪sphere B x, sphere B y⟫ ≤ 1 - ‖x - y‖ ^ 2 / (2 * B) := by
  have h := extend_gap B x y
  rw [norm_sub_sq_real (extend B x) (extend B y), extend_norm hx, extend_norm hy] at h
  rw [sphere, sphere, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt hb.le]
  field_simp
  linarith

/-- A code of unit vectors with the same indexing set and a prescribed
upper bound on inner products between distinct members. -/
def IsCode (s : Set E) (f : E → WithLp 2 (E × ℝ)) (c : ℝ) : Prop :=
  Function.Injective f ∧ (∀ x ∈ s, ‖f x‖ = 1) ∧
    s.Pairwise (fun x y => ⟪f x, f y⟫ ≤ c)

/-- The arithmetic step after applying the external separation estimate
at t = 1/4, with the same δ as in the paper. -/
lemma separation {δ : ℝ} (hδ : δ ≤ 1/250) (hL : 0 ≤ L) :
    1.24 * L ≤ (1 + 1/4 - δ) * (1 - δ) * L := by
  apply mul_le_mul_of_nonneg_right _ hL
  nlinarith [sq_nonneg δ]

variable {s : Set E}

/-- The ordinary ball, used to count the retained marks. -/
theorem retained (hL : 0 < L) (cap : ∀ x ∈ s, ‖x‖ ^ 2 ≤ L)
    (gap : s.Pairwise fun x y => 1.24 * L ≤ ‖x - y‖ ^ 2) :
    IsCode s (sphere L) 0.38 := by
  refine ⟨injective hL, fun x hx => unit_norm hL (cap x hx), ?_⟩
  intro x hx y hy hxy
  apply (inner_le hL (cap x hx) (cap y hy)).trans
  have h := gap hx hy hxy
  field_simp
  linarith

/-- For partners of P, translate before lifting. The precise bound from
the separation 1.24 L is 13/75, rounded up to 0.175 in the paper. -/
theorem partners (P : E) (hL : 0 < L)
    (cap : ∀ Q ∈ s, ‖Q‖ ^ 2 ≤ L)
    (triple : ∀ Q ∈ s, ∃ W, P + Q + W = 0 ∧ ‖W‖ ^ 2 ≤ ‖Q‖ ^ 2 ∧ ‖Q‖ ^ 2 ≤ ‖P‖ ^ 2)
    (gap : s.Pairwise fun x y => 1.24 * L ≤ ‖x - y‖ ^ 2) :
    IsCode s (sphere (3/4 * L) ∘ shift P) 0.175 := by
  have hb : 0 < 3/4 * L := by positivity
  have small (Q : E) (hq : Q ∈ s) : ‖shift P Q‖ ^ 2 ≤ 3/4 * L := by
    obtain ⟨W, sum, hw, hp⟩ := triple Q hq
    exact (radius sum hp hw).trans (mul_le_mul_of_nonneg_left (cap Q hq) (by norm_num))
  have hi : Function.Injective (shift P) := fun _ _ h => add_right_cancel h
  refine ⟨(injective hb).comp hi, fun x hx => unit_norm hb (small x hx), ?_⟩
  intro x hx y hy hxy
  apply (inner_le hb (small x hx) (small y hy)).trans
  rw [difference]
  apply le_trans _ (by norm_num : (13:ℝ)/75 ≤ 0.175)
  have h := gap hx hy hxy
  field_simp
  linarith

#print axioms centre
#print axioms difference
#print axioms radius
#print axioms dimension
#print axioms separation
#print axioms retained
#print axioms partners

end TranslatedBall

