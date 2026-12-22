import ClassBoundReduce
import FieldTailClasses

/-!
# Integral bases for the two lattices in the multiplication pencil

The same reduction is applied to the ring of integers and, separately,
to an ideal whose square is principal. The scale on the ideal is determined
by the generator of its square.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type} [Field K] [NumberField K]

open scoped Real nonZeroDivisors
open TwoMarked.FieldTail

lemma order_initial (hK : finrank ℚ K = 3) :
    Candidate hK (Set.range (algebraMap (𝓞 K) K)) 1 (bq hK) := by
  refine ⟨?_,by rw [Basis.det_self,abs_one]⟩
  ext x
  rw [bq,Basis.coe_reindex,(three hK).symm.surjective.range_comp]
  exact mem_span_integralBasis K

lemma small_order (hK : finrank ℚ K = 3) :
    ∃ b : Basis (Fin 3) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧ (∀ i, 1 ≤ house (b i)) ∧
      house (b 0) * house (b 1) * house (b 2) ≤ 4 * √(D K) := by
  let L := Set.range (algebraMap (𝓞 K) K)
  have hi (x : K) (hx : x ∈ L) : IsIntegral ℤ x := by
    obtain ⟨z,rfl⟩ := hx
    exact z.property
  obtain ⟨b,hs,_,_,_,hp⟩ := reduced (m:=1) one_pos (δ := (1:K)) one_ne_zero
    (by simp) ⟨_,order_initial hK⟩ hi (fun x hx y hy => by
      rw [div_one]; exact (hi x hx).mul (hi y hy))
  have hb (i : Fin 3) : IsIntegral ℤ (b i) :=
    hi _ (by rw [show L = _ from hs.symm]; exact Submodule.subset_span (Set.mem_range_self _))
  refine ⟨b,hb,fun i => one_le_house_of_isIntegral (hb i) (b.ne_zero i),?_⟩
  have hw (i : Fin 3) : house (b i) ≤ side 1 b i := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro φ
    let ψ := RingHom.equivRatAlgHom K ℂ φ
    change ‖ψ (b i)‖ ≤ _
    simpa only [radius,map_one,norm_one,Real.sqrt_one,div_one] using
      radius_le_sqrt 1 (b i) ψ
  apply le_trans _ hp
  exact mul_le_mul (mul_le_mul (hw 0) (hw 1) (house_nonneg _)
    (Real.sqrt_nonneg _)) (hw 2) (house_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma ideal_initial (hK : finrank ℚ K = 3) (I : (Ideal (𝓞 K))⁰) :
    ∃ b, Candidate hK (idealSet (I : Ideal (𝓞 K)))
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℚ) b := by
  let J := FractionalIdeal.mk0 K I
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ J :=
    Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex,← finrank_eq_card_chooseBasisIndex,
        fractionalIdeal_rank])
  let b := (basisOfFractionalIdeal K J).reindex e.symm
  refine ⟨b ∘ (three hK).symm,?_,?_⟩
  · ext x
    rw [(three hK).symm.surjective.range_comp]
    unfold b
    rw [Basis.coe_reindex,e.symm.symm.surjective.range_comp]
    change x ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal K J)) ↔ _
    rw [mem_span_basisOfFractionalIdeal]
    change x ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ↔ _
    rw [show (J : FractionalIdeal (𝓞 K)⁰ K) = _ from FractionalIdeal.coe_mk0 K I,
        FractionalIdeal.mem_coeIdeal]
    rfl
  · rw [bq,Basis.det_reindex,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    have h := det_basisOfFractionalIdeal_eq_absNorm K J e
    apply h.trans
    rw [show (J : FractionalIdeal (𝓞 K)⁰ K) = _ from FractionalIdeal.coe_mk0 K I,
        FractionalIdeal.coeIdeal_absNorm]

lemma ideal_square (I : (Ideal (𝓞 K))⁰) (a : 𝓞 K)
    (ha : (I : Ideal (𝓞 K)) * I = Ideal.span {a}) :
    |Algebra.norm ℚ (a:K)| = (Ideal.absNorm (I : Ideal (𝓞 K)):ℚ)^2 := by
  have h := congrArg Ideal.absNorm ha
  rw [map_mul, ← sq,Ideal.absNorm_span_singleton] at h
  rw [← Algebra.coe_norm_int, ← Nat.cast_pow,h, Nat.cast_natAbs,Int.cast_abs]

omit [NumberField K] in
lemma ideal_div_integral (I : (Ideal (𝓞 K))⁰) (a : 𝓞 K) (hn : a ≠ 0)
    (ha : (I : Ideal (𝓞 K)) * I = Ideal.span {a}) :
    ∀ x ∈ idealSet (I : Ideal (𝓞 K)), ∀ y ∈ idealSet (I : Ideal (𝓞 K)),
      IsIntegral ℤ (x*y/(a:K)) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hg := Ideal.mul_mem_mul hx hy
  rw [ha,Ideal.mem_span_singleton] at hg
  obtain ⟨z,hz⟩ := hg
  have ha₀ := (map_ne_zero_iff _ (RingOfIntegers.coe_injective (K := K))).mpr hn
  rw [← map_mul,hz,map_mul, RingOfIntegers.coe_eq_algebraMap,mul_div_cancel_left₀ _ ha₀]
  exact z.property

end TwoMarked.ClassBound.Reduce
