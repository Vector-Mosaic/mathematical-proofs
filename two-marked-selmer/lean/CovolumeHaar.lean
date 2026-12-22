import CovolumeIwasawa
import CovolumeArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Haar measure in Iwasawa coordinates

The invariant base measure and Lebesgue angular measure are preserved by
left translation, since the fibre is rotated by an angle depending only
on the base point. The central sign bisects each fibre.
-/
noncomputable section
open Matrix UpperHalfPlane MeasureTheory Set Real
open scoped MatrixGroups Modular ENNReal
namespace TwoMarked.Covolume

scoped instance sl_measurableSpace : MeasurableSpace SL(2,ℝ) := borel _
scoped instance sl_borelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩
scoped instance sl_secondCountable : SecondCountableTopology SL(2,ℝ) :=
  frame.symm.secondCountableTopology

def baseSpin : Measure (ℍ × Turn) := ENNReal.ofReal (1/2) • volume

def slHaar : Measure SL(2,ℝ) := baseSpin.map frame

theorem frame_preserves : MeasurePreserving frame baseSpin slHaar :=
  ⟨frame.continuous.measurable, rfl⟩

theorem frame_inverse_preserves : MeasurePreserving frame.symm slHaar baseSpin :=
  MeasurePreserving.symm frame.toMeasurableEquiv frame_preserves

theorem twist_preserves (g : SL(2,ℝ)) :
    MeasurePreserving (fun x : ℍ × Turn => (g • x.1, twist g x.1 + x.2)) baseSpin baseSpin := by
  have hb : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
    measurePreserving_smul (SpecialLinearGroup.mapGL ℝ g) volume
  have hf : Measurable (Function.uncurry fun z t => twist g z + t) := by
    unfold Function.uncurry
    fun_prop
  have h := hb.skew_product (μc := volume) (μd := volume) hf
    (Filter.Eventually.of_forall fun z => (measurePreserving_add_left volume (twist g z)).map_eq)
  exact h.smul_measure _

theorem left_preserves (g : SL(2,ℝ)) :
    MeasurePreserving (fun x => g*x) slHaar slHaar := by
  have h := frame_preserves.comp ((twist_preserves g).comp frame_inverse_preserves)
  convert h using 1
  ext1 x
  change g*x = frame (g • (frame.symm x).1, twist g (frame.symm x).1 + (frame.symm x).2)
  rw [frame_translate, Prod.mk.eta, frame.apply_symm_apply]

instance sl_left : slHaar.IsMulLeftInvariant :=
  ⟨fun g => (left_preserves g).map_eq⟩

def turnVec (t : Turn) : ℂ := AddCircle.homeomorphCircle' t

def half : Set Turn := {t | 0 < (turnVec t).im ∨ (turnVec t).im = 0 ∧ 0 < (turnVec t).re}

theorem turnVec_antipode (t : Turn) : turnVec (↑π + t) = -turnVec t := by
  have h : AddCircle.homeomorphCircle' ((π : Turn) + t) = -AddCircle.homeomorphCircle' t := by
    have he := Real.Angle.toCircle_add (↑π : Real.Angle) t
    have hp : Circle.exp π = -1 := Circle.coe_injective Complex.exp_pi_mul_I
    rw [Real.Angle.toCircle_coe, hp, neg_mul, one_mul] at he
    exact he
  rw [turnVec, h, Circle.coe_neg]
  rfl

@[fun_prop] theorem continuous_turnVec : Continuous turnVec :=
  (show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).comp
    AddCircle.homeomorphCircle'.continuous

@[measurability] theorem measurable_half : MeasurableSet half :=
  (measurableSet_lt (measurable_const (a := (0:ℝ))) (Complex.continuous_im.comp continuous_turnVec).measurable).union
    ((measurableSet_eq_fun (Complex.continuous_im.comp continuous_turnVec).measurable
      (measurable_const (a := (0:ℝ)))).inter (measurableSet_lt (measurable_const (a := (0:ℝ)))
        (Complex.continuous_re.comp continuous_turnVec).measurable))

theorem antipode_half (t : Turn) : (↑π + t : Turn) ∈ half ↔ t ∉ half := by
  have hu : turnVec t ≠ 0 := Circle.coe_ne_zero _
  have hu' : ¬ ((turnVec t).re = 0 ∧ (turnVec t).im = 0) :=
    fun he => hu (Complex.ext he.1 he.2)
  simp only [half, Set.mem_ofPred_eq, turnVec_antipode, Complex.neg_im, Complex.neg_re]
  grind

theorem half_mass : volume half = ENNReal.ofReal π := by
  have h : volume halfᶜ = volume half := by
    have hs : halfᶜ = (fun t : Turn => (π : Turn) + t) ⁻¹' half :=
      Set.ext fun t => (antipode_half t).symm
    rw [hs, (measurePreserving_add_left volume (π : Turn)).measure_preimage
      measurable_half.nullMeasurableSet]
  have hh := measure_add_measure_compl (μ := volume) measurable_half
  rw [h, AddCircle.measure_univ] at hh
  have he := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_ofReal (by positivity)] at he
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume half), show (volume half).toReal = π by linarith]

def realDomain : Set SL(2,ℝ) := frame.symm ⁻¹' (𝒟 ×ˢ half)

theorem realDomain_measurable : MeasurableSet realDomain :=
  (ModularGroup.isClosed_fd.measurableSet.prod measurable_half).preimage
    frame.symm.continuous.measurable

theorem realDomain_mass : slHaar realDomain = ENNReal.ofReal (π^2/6) := by
  rw [realDomain, frame_inverse_preserves.measure_preimage
    ((ModularGroup.isClosed_fd.measurableSet.prod measurable_half).nullMeasurableSet),
    baseSpin, smul_apply, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_prod,
    area_closed, half_mass, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem exceptional_null :
    slHaar {g | g • I ∈ 𝒟 \ 𝒟ᵒ} = 0 := by
  have he : {g : SL(2,ℝ) | g • I ∈ 𝒟 \ 𝒟ᵒ} =
      frame.symm ⁻¹' ((𝒟 \ 𝒟ᵒ) ×ˢ (Set.univ : Set Turn)) := by
    ext g
    simp [frame_fst]
  rw [he, frame_inverse_preserves.measure_preimage
    (((ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).prod
      MeasurableSet.univ).nullMeasurableSet), baseSpin, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_prod, area_boundary, zero_mul, mul_zero]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.realDomain_mass
#print axioms TwoMarked.Covolume.left_preserves
