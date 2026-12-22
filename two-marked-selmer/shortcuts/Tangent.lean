import Mathlib

/-!
# A test for failure of divisibility by two

The tangent at U passes through −2U. Evaluate its intersection polynomial
at the abscissa of a point fixed by negation. This gives a square obstruction
in every characteristic. Over a finite field with q elements of characteristic
above three, (q − 1)³ / 2 distinct ordered labels pass this explicit test.
-/

noncomputable section
open Polynomial WeierstrassCurve.Affine

namespace Tangent
variable {K : Type*} [Field K] [DecidableEq K]

/-- The x-coordinate of any affine double differs from the x-coordinate
of a point fixed by negation by a square. -/
theorem square_of_double {W : WeierstrassCurve.Affine K} {s t r u : K}
    (hs : W.Equation s t) (ht : t = W.negY s t) (hr : W.Nonsingular r u)
    (U : W.Point) (h : U + U = Point.some r u hr) : IsSquare (r-s) := by
  cases U with
  | zero => exact False.elim (Point.some_ne_zero hr h.symm)
  | some x y hu =>
    have hy : y ≠ W.negY x y := by
      intro e
      rw [Point.add_self_of_Y_eq e] at h
      exact Point.some_ne_zero hr h.symm
    have hx : s ≠ x := by
      rintro rfl
      have eq : y = t := by simpa only [← ht, or_self] using Y_eq_of_X_eq hu.1 hs rfl
      exact hy (by rwa [eq])
    rw [Point.add_self_of_Y_ne hy] at h
    have hrx := (Point.some.inj h).1
    have factor := addPolynomial_slope hu.1 hu.1 (fun e => hy e.2)
    rw [hrx] at factor
    let m := W.slope x x y y
    have at_s : (W.addPolynomial x y m).eval s = (m*(s-x)+y-t)^2 := by
      simp only [addPolynomial, polynomial, linePolynomial, eval_sub, eval_add, eval_mul,
        eval_pow, eval_C, eval_X]
      rw [equation_iff] at hs
      rw [negY] at ht
      linear_combination hs + (m*(s-x)+y-t) * ht
    unfold m at at_s
    rw [factor] at at_s
    simp only [eval_neg, eval_mul, eval_sub, eval_C, eval_X] at at_s
    use (m*(s-x)+y-t)/(s-x)
    have hne := sub_ne_zero.mpr hx
    field_simp
    linear_combination at_s

/-- The family in the statement of the mean. -/
def curve (a b r s : K) : WeierstrassCurve K :=
  let h := -r-s
  ⟨a, 0, b, r*s + r*h + s*h, -(r*s*h)⟩

/-- When b = −as the second mark is fixed by negation. -/
theorem mark_not_double {a b r s : K} (hb : b = -a*s) (hn : ¬ IsSquare (r-s))
    (hr : (curve a b r s).toAffine.Nonsingular r 0) (U : (curve a b r s).toAffine.Point) :
    U + U ≠ Point.some r 0 hr := by
  intro h
  apply hn
  refine square_of_double (t := 0) ?_ ?_ hr U h
  · rw [equation_iff]
    dsimp [curve, WeierstrassCurve.toAffine]
    ring
  · dsimp [curve, WeierstrassCurve.toAffine, negY]
    rw [hb]
    ring

section Count
open Finset

omit [DecidableEq K] in
theorem delta (a r s : K) :
    let u := r-s
    let v := -r-2*s
    (curve a (-a*s) r s).Δ = (u*v)^2 * ((4*(v-u)-a^2)^2 - 16*a^2*u) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

omit [DecidableEq K] in
theorem delta_ne {a r s : K} (h₂ : (2:K) ≠ 0)
    (ha : a ≠ 0) (hu : ¬IsSquare (r-s)) (hv : -r-2*s ≠ 0) :
    (curve a (-a*s) r s).Δ ≠ 0 := by
  have hu0 : r-s ≠ 0 := fun h => hu (by rw [h]; exact ⟨0, by simp⟩)
  rw [delta]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hu0 hv)) ?_
  intro h
  have h₄ : (4:K) ≠ 0 := by
    rw [show (4:K) = 2^2 by ring]
    exact pow_ne_zero _ h₂
  apply hu
  use (4*((-r-2*s)-(r-s))-a^2)/(4*a)
  field_simp
  linear_combination -h

/-- Recover the ordered label from a, u = r − s, v = −r − 2s, setting b = −as. -/
def label (t : K × K × K) : K × K × K × K :=
  let (a,u,v) := t
  let s := -(u+v)/3
  (a, -a*s, u+s, s)

omit [DecidableEq K] in
theorem label_injective (h₃ : (3:K) ≠ 0) : Function.Injective (label (K := K)) := by
  apply Function.LeftInverse.injective (g := fun ⟨a,_,r,s⟩ => (a, r-s, -r-2*s))
  rintro ⟨a,u,v⟩
  simp only [label, Prod.mk.injEq]
  refine ⟨trivial, by ring, ?_⟩
  field_simp
  ring

variable (K) [Fintype K]

def nonsquares : Finset K := univ.filter fun x => quadraticChar K x = -1

theorem twice_nonsquares (hc : ringChar K ≠ 2) :
    2 * (nonsquares K).card = Fintype.card K - 1 := by
  have he (x : K) : quadraticChar K x + 2 * (if quadraticChar K x = -1 then 1 else 0) +
      (if x = 0 then 1 else 0) = 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> norm_num [h,hx]
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib, sum_add_distrib, quadraticChar_sum_zero hc, ← mul_sum] at hs
  simp only [sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one,
    filter_eq', mem_univ, ite_true, card_singleton] at hs
  norm_cast at hs
  change 0 + 2 * (nonsquares K).card + 1 = Fintype.card K at hs
  omega

def labels : Finset (K × K × K × K) :=
  ((univ.erase 0) ×ˢ (nonsquares K ×ˢ (univ.erase 0))).image label

/-- Count the injectively parametrized family without truncating the quotient. -/
theorem twice_labels_card (hc : ringChar K ≠ 2) (h₃ : (3:K) ≠ 0) :
    2 * (labels K).card = (Fintype.card K - 1)^3 := by
  have h := twice_nonsquares K hc
  unfold labels
  rw [card_image_of_injective _ (label_injective h₃), card_product, card_product,
    card_erase_of_mem (mem_univ _), card_univ, ← h]
  ring

theorem labels_card (hc : ringChar K ≠ 2) (h₃ : (3:K) ≠ 0) :
    (labels K).card = (Fintype.card K - 1)^3 / 2 := by
  rw [← twice_labels_card K hc h₃]
  omega

variable {K}

/-- Each label in this set is nonsingular and the first mark survives modulo doubling. -/
theorem labels_valid (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) {a b r s : K}
    (h : (a,b,r,s) ∈ labels K) :
    (curve a b r s).Δ ≠ 0 ∧ b = -a*s ∧ ¬ IsSquare (r-s) ∧
      ∃ hr : (curve a b r s).toAffine.Nonsingular r 0, ∀ U : (curve a b r s).toAffine.Point,
        U + U ≠ Point.some r 0 hr := by
  obtain ⟨⟨a',u,v⟩,hmem,heq⟩ := mem_image.mp h
  simp only [mem_product, mem_erase, mem_univ, and_true, nonsquares, mem_filter, true_and,
    quadraticChar_neg_one_iff_not_isSquare] at hmem
  obtain ⟨ha,hu,hv⟩ := hmem
  simp only [label,Prod.mk.injEq] at heq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := heq
  let s := -(u+v)/3
  have hn : ¬IsSquare (u+s-s) := by rwa [add_sub_cancel_right]
  have hv' : -(u+s)-2*s ≠ 0 := by
    rw [show -(u+s)-2*s = v by unfold s; field_simp; ring]
    exact hv
  have hΔ := delta_ne h₂ ha hn hv'
  refine ⟨hΔ,rfl,hn,?_,?_⟩
  · apply (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    rw [equation_iff]
    dsimp [curve, WeierstrassCurve.toAffine]
    ring
  · exact mark_not_double rfl hn _

end Count

end Tangent

#print axioms Tangent.square_of_double
#print axioms Tangent.mark_not_double
#print axioms Tangent.delta
#print axioms Tangent.labels_valid
#print axioms Tangent.labels_card
