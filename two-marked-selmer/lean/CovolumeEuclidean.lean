import CovolumeFour
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Euclidean expression for the Iwasawa measure -/

noncomputable section
open MeasureTheory Set Real UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace TwoMarked.Covolume

abbrev Triple := Fin 3 → ℝ

def block : Triple ≃ᵐ (ℂ × ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (2 : Fin 3)).trans
    MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.finTwoArrow.trans Complex.measurableEquivRealProd.symm).prodCongr
      (MeasurableEquiv.refl ℝ))

theorem block_apply (z : Triple) : block z = (⟨z 0,z 1⟩,z 2) := rfl

theorem block_preserves : MeasurePreserving block volume volume := by
  have ha := volume_preserving_piFinSuccAbove (fun _ => ℝ) (2 : Fin 3)
  have hb := (MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod).comp (volume_preserving_finTwoArrow ℝ)
  exact (hb.prod (MeasurePreserving.id volume)).comp (Measure.measurePreserving_swap.comp ha)

def stripRegion : Set (ℂ × ℝ) :=
  (range UpperHalfPlane.coe) ×ˢ Ioc (-π) (-π + 2*π)

theorem stripRegion_measurable : MeasurableSet stripRegion :=
  measurableEmbedding_coe.measurableSet_range.prod measurableSet_Ioc

def angle (t : Turn) : ℝ := (AddCircle.equivIoc (2*π) (-π) t).1

def ambient (x : ℍ × Turn) : ℂ × ℝ := (x.1, angle x.2)

def embed (x : ℍ × Turn) : Triple := block.symm (ambient x)

theorem embed_apply (x : ℍ × Turn) : embed x = ![x.1.re,x.1.im,angle x.2] := by
  apply block.injective
  rw [embed,block.apply_symm_apply,block_apply]
  rfl

theorem embed_injective : Function.Injective embed := by
  intro a b h
  have he := block.symm.injective h
  exact Prod.ext (UpperHalfPlane.ext (congrArg Prod.fst he))
    ((AddCircle.equivIoc (2*π) (-π)).injective (Subtype.ext (congrArg Prod.snd he)))

def flatBase : Measure (ℍ × Turn) := (volume.comap UpperHalfPlane.coe).prod volume

theorem ambient_preserves :
    MeasurePreserving ambient flatBase (volume.restrict stripRegion) := by
  have ha : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe,measurableEmbedding_coe.map_comap _⟩
  have hb : MeasurePreserving angle volume (volume.restrict (Ioc (-π) (-π+2*π))) := by
    have h : MeasurePreserving (Subtype.val : Ioc (-π) (-π+2*π) → ℝ)
        (volume.comap Subtype.val) (volume.restrict (Ioc (-π) (-π+2*π))) :=
      ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc _⟩
    exact h.comp (AddCircle.measurePreserving_equivIoc (2*π))
  rw [stripRegion, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ha.prod hb

theorem embed_preserves : MeasurePreserving embed flatBase
    (volume.restrict (block ⁻¹' stripRegion)) := by
  have h := block_preserves.restrict_preimage stripRegion_measurable
  exact (MeasurePreserving.symm block h).comp ambient_preserves

def weight (z : Triple) := ENNReal.ofReal (1 / (2 * z 1 ^ 2))

theorem weight_embed (x : ℍ × Turn) :
    weight (embed x) = ENNReal.ofReal (1/2) *
      ↑((1 / NNReal.mk x.1.im x.1.im_pos.le : NNReal) ^ 2) := by
  rw [weight,embed_apply,ENNReal.coe_nnreal_eq,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

theorem baseSpin_integral {s : Set Triple} (hs : MeasurableSet s)
    (h : s ⊆ block ⁻¹' stripRegion) : baseSpin (embed ⁻¹' s) = ∫⁻ z in s, weight z := by
  let d (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal)^2)
  have hd : Measurable d := by unfold d; fun_prop
  have hwt : Measurable weight := by unfold weight; fun_prop
  have he : baseSpin = ENNReal.ofReal (1/2) • flatBase.withDensity (fun v => d v.1) := by
    rw [baseSpin,Measure.volume_eq_prod,UpperHalfPlane.volume_def,flatBase,
      ← prod_withDensity_left hd]
  rw [he, smul_apply, smul_eq_mul, withDensity_apply _ (embed_preserves.measurable hs),
    ← lintegral_const_mul _ (show Measurable (fun a : ℍ × Turn => d a.1) from hd.comp measurable_fst)]
  have hm := embed_preserves.setLIntegral_comp_preimage hs hwt
  rw [Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left h] at hm
  simpa only [weight_embed] using hm

end TwoMarked.Covolume
