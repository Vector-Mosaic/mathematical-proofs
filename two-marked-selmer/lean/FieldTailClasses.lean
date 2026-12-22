import FieldTailGeometry
import ClassBoundGenerator

/-!
# Field isomorphism and automorphism factors in the cubic first moment

A fixed embedding into ℂ bounds the size of a field automorphism group
by the degree. For a given automorphism two ideals homothetic to the
image of the same lattice have the same ordinary ideal class. This only
uses the elementary equality criterion for the class group.
-/

noncomputable section
open NumberField Finset TwoMarked.ClassBound
open scoped Classical nonZeroDivisors
namespace TwoMarked.FieldTail

structure Cubic where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  degree : Module.finrank ℚ F = 3

attribute [instance] Cubic.field Cubic.nf

def Cubic.Isomorphic (k l : Cubic) := Nonempty (k.F ≃ₐ[ℚ] l.F)

lemma Cubic.auts (k : Cubic) : Fintype.card (k.F ≃ₐ[ℚ] k.F) ≤ 3 := by
  let φ : k.F →+* ℂ := Classical.arbitrary _
  rw [← k.degree, ← Embeddings.card _ ℂ]
  exact Fintype.card_le_of_injective (fun σ : k.F ≃ₐ[ℚ] k.F => φ.comp σ.toRingEquiv.toRingHom)
    (fun _ _ h => AlgEquiv.ext (fun x => φ.injective (DFunLike.congr_fun h x)))

variable {K : Type} [Field K] [NumberField K]

def idealSet (I : Ideal (𝓞 K)) : Set K := (algebraMap (𝓞 K) K) '' (I : Set (𝓞 K))

omit [NumberField K] in
lemma idealSet_scale (I : Ideal (𝓞 K)) (x : 𝓞 K) :
    idealSet (Ideal.span {x} * I) = (fun z => algebraMap (𝓞 K) K x * z) '' idealSet I := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    exact ⟨_,⟨w,hw,rfl⟩,(map_mul _ _ _).symm⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨_,Ideal.mem_span_singleton_mul.mpr ⟨w,hw,rfl⟩,map_mul _ _ _⟩

theorem class_of_scaling (I J : (Ideal (𝓞 K))⁰) (w : K) (hw : w ≠ 0)
    (eq : (fun x => w*x) '' idealSet (I : Ideal (𝓞 K)) = idealSet (J : Ideal (𝓞 K))) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨x,y,hy,h⟩ := IsFractionRing.div_surjective (𝓞 K) w
  have hx : x ≠ 0 := by rintro rfl; simp [hw.symm] at h
  have hy' := nonZeroDivisors.ne_zero hy
  have hyy := (map_ne_zero_iff _ (RingOfIntegers.coe_injective (K := K))).mpr hy'
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨x,y,hx,hy',?_⟩
  have hset : idealSet (Ideal.span {x} * (I : Ideal (𝓞 K))) =
      idealSet (Ideal.span {y} * (J : Ideal (𝓞 K))) := by
    rw [idealSet_scale,idealSet_scale,← eq,Set.image_image]
    exact congrArg (fun f : K → K => f '' idealSet (I : Ideal (𝓞 K))) (funext fun z => by
      rw [← mul_assoc, mul_comm _ w, (div_eq_iff hyy).mp h])
  exact SetLike.coe_injective (Set.image_injective.mpr RingOfIntegers.coe_injective hset)

lemma Frame.related_refl (r : Frame) : r.Related r := by
  exact ⟨AlgEquiv.refl,1,one_ne_zero,by simp⟩

lemma Frame.related_symm {r s : Frame} (h : r.Related s) : s.Related r := by
  obtain ⟨σ,w,hw,h⟩ := h
  refine ⟨σ.symm,(σ.symm w)⁻¹,by simp [hw],?_⟩
  rw [←h,Set.image_image]
  simp [hw]

structure IdealData (c : TwoClasses K) where
  I : (Ideal (𝓞 K))⁰
  repr_class : ClassGroup.mk0 I = c.val
  p : Projection K
  b : Module.Basis (Fin 3) ℚ K
  basis : (Submodule.span ℤ (Set.range b) : Set K) = idealSet (I : Ideal (𝓞 K))

abbrev IdealData.frame {c : TwoClasses K} (d : IdealData c) : Frame :=
  ⟨K,d.p,d.b⟩

theorem IdealData.same_image {a b c : TwoClasses K}
    (d : ∀ x : TwoClasses K, IdealData x) (σ : K ≃ₐ[ℚ] K)
    (hb : ∃ w : K, w ≠ 0 ∧ (fun z => w * σ z) '' ((d a).frame.lattice : Set K) =
      ((d b).frame.lattice : Set K))
    (hc : ∃ w : K, w ≠ 0 ∧ (fun z => w * σ z) '' ((d a).frame.lattice : Set K) =
      ((d c).frame.lattice : Set K)) : b = c := by
  obtain ⟨v,hv,hb⟩ := hb
  obtain ⟨w,hw,hc⟩ := hc
  apply Subtype.ext
  rw [← (d b).repr_class, ← (d c).repr_class]
  apply class_of_scaling _ _ (w/v) (div_ne_zero hw hv)
  rw [← (d b).basis, ← (d c).basis]
  change (fun z => w/v*z) '' ((d b).frame.lattice : Set K) = ((d c).frame.lattice : Set K)
  rw [←hb,←hc,Set.image_image]
  simp only [← mul_assoc, div_mul_cancel₀ _ hv]

theorem select_classes (k : Cubic) (d : ∀ x : TwoClasses k.F, IdealData x) :
    ∃ T : Finset (TwoClasses k.F), h₂ k.F ≤ 3 * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, (d i).frame.Related (d j).frame → i = j := by
  let := Fintype.ofFinite (TwoClasses k.F)
  let R (i j : TwoClasses k.F) := (d i).frame.Related (d j).frame
  obtain ⟨T,_,hs,hcov⟩ := representatives univ R (fun _ => Frame.related_refl _)
    (fun _ _ => Frame.related_symm)
  refine ⟨T,?_,hs⟩
  have small (j : TwoClasses k.F) : (univ.filter (R j)).card ≤ 3 := by
    let B := univ.filter (R j)
    have existsMaps (i : B) : ∃ (σ : k.F ≃ₐ[ℚ] k.F) (w : k.F), w ≠ 0 ∧
        (fun z => w*σ z) '' ((d j).frame.lattice : Set k.F) =
          ((d i.val).frame.lattice : Set k.F) := (mem_filter.mp i.property).2
    choose σ hσ using existsMaps
    have inj : Function.Injective σ := by
      intro i l h
      have eq := hσ i
      rw [h] at eq
      exact Subtype.ext (IdealData.same_image d (σ l) eq (hσ l))
    simpa only [Fintype.card_coe] using (Fintype.card_le_of_injective σ inj).trans k.auts
  have cov : univ ⊆ T.biUnion (fun j => univ.filter (R j)) := by
    intro i hi
    obtain ⟨j,hj,h⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,Frame.related_symm h⟩⟩
  calc
    h₂ k.F = (univ : Finset (TwoClasses k.F)).card := by rw [h₂, Nat.card_eq_fintype_card, card_univ]
    _ ≤ _ := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, 3 := sum_le_sum fun j _ => small j
    _ = _ := by simp [mul_comm]

end TwoMarked.FieldTail
