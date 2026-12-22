import ClassBoundOrder
import FieldTailProjection
import FieldTailRaw

/-!
# Small bases for an ideal multiplication pencil

The determinant-normalized embedding metric on I bounds all the
coefficients of xy/δ by a product of lengths. The unscaled metric on the
ring of integers supplies two integral projection coordinates, both
vanishing on the rational line. The constants below are uniform in the
cubic field, its signature and the chosen two-torsion class.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type} [Field K] [NumberField K]

open scoped Real nonZeroDivisors
open TwoMarked.FieldTail

lemma small_ideal (hK : finrank ℚ K = 3) (I : (Ideal (𝓞 K))⁰) (a : 𝓞 K)
    (hn : a ≠ 0) (ha : (I : Ideal (𝓞 K)) * I = Ideal.span {a}) :
    ∃ b : Basis (Fin 3) ℚ K,
      (Submodule.span ℤ (Set.range b) : Set K) = idealSet (I : Ideal (𝓞 K)) ∧
      let s := side (a:K) b
      (∀ i, 1 ≤ s i) ∧ Monotone s ∧
      √(D K) ≤ 2 * (s 0*s 1*s 2) ∧ s 0*s 1*s 2 ≤ 4 * √(D K) := by
  have hm : 0 < (Ideal.absNorm (I : Ideal (𝓞 K)):ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I))
  have hδ : (a:K) ≠ 0 := Subtype.coe_ne_coe.mpr hn
  refine reduced hm hδ (ideal_square I a ha) (ideal_initial hK I) ?_
    (ideal_div_integral I a hn ha)
  rintro _ ⟨x,_,rfl⟩
  exact x.property

private lemma raw (k : Cubic) (i : TwoClasses k.F) : Nonempty (Raw 144 k i) := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective i.val
  have he : ClassGroup.mk0 I = (ClassGroup.mk0 I)⁻¹ := by
    rw [hI, eq_inv_iff_mul_eq_one, ← sq]
    exact i.property
  obtain ⟨δ,hδ,hJ⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
  have hδ' : (δ:k.F) ≠ 0 := Subtype.coe_ne_coe.mpr hδ
  obtain ⟨b,hb,hl,ho,hd,he'⟩ := small_ideal k.degree I δ hδ hJ
  let s := side (δ:k.F) b
  obtain ⟨t,ht,ht₀,ht₁⟩ := small_order k.degree
  obtain ⟨u,v,p,hu,hv,huv,hvu,hsnd,hint,hest⟩ :=
    order_projection k.degree t ht ht₀ ht₁ (δ:k.F) hδ'
  let d : IdealData i := ⟨I,hI,p,b,hb⟩
  have hsp : 0 ≤ s 0 * s 1 * s 2 := mul_nonneg
    (mul_nonneg (zero_le_one.trans (hl _)) (zero_le_one.trans (hl _)))
    (zero_le_one.trans (hl _))
  have h₀ : 1 ≤ 3*s 0 := by linarith only [show 1 ≤ s 0 from hl 0]
  have h₁ : 3*s 0 ≤ 3*s 1 := mul_le_mul_of_nonneg_left
    (ho (show (0:Fin 3) ≤ 1 by decide)) (by norm_num)
  have h₂ : 3*s 1 ≤ 3*s 2 := mul_le_mul_of_nonneg_left
    (ho (show (1:Fin 3) ≤ 2 by decide)) (by norm_num)
  have h₃ : √(D k.F) ≤ 3*s 0*(3*s 1)*(3*s 2) := by
    change √(D k.F) ≤ 2 * (s 0*s 1*s 2) at hd
    linarith only [hd,hsp]
  have h₄ : 3*s 0*(3*s 1)*(3*s 2) ≤ 144 * √(D k.F) := by
    change s 0*s 1*s 2 ≤ 4 * √(D k.F) at he'
    linarith only [he',hsp]
  refine ⟨u,v,3*s 0,3*s 1,3*s 2,hu,hv,h₀,h₁,h₂,huv,hvu,h₃,h₄,d,hsnd,
    μ (δ:k.F), μ_nonneg _,μ_tri _,μ_scale _,?_,?_,?_⟩
  · intro j
    fin_cases j <;> exact μ_le k.degree _ _
  · intro x hx y hy
    apply hint
    apply ideal_div_integral I δ hδ hJ
    · rw [← hb]
      exact hx
    · rw [← hb]
      exact hy
  · intro x y
    have hq : 144 * house (x*y/(δ:k.F)) ≤ 144 * μ (δ:k.F) x * μ (δ:k.F) y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (house_div _ _) (by norm_num)
    exact ⟨(hest (x*y)).1.trans (div_le_div_of_nonneg_right hq (zero_le_one.trans hu)),
      (hest (x*y)).2.trans (div_le_div_of_nonneg_right hq (zero_le_one.trans (hu.trans hv)))⟩

theorem raw_bases : RawBases := ⟨144,by norm_num,raw⟩

end TwoMarked.ClassBound.Reduce

#print axioms TwoMarked.ClassBound.Reduce.raw_bases
