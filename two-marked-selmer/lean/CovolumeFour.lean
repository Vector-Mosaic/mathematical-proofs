import CovolumeModular
import CovolumeProduct
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Unfolding the four independent modular factors
-/
noncomputable section
open Matrix UpperHalfPlane MeasureTheory Set Real
open scoped MatrixGroups Modular ENNReal Pointwise
namespace TwoMarked.Covolume

scoped instance : LocallyCompactSpace SL(2,ℝ) :=
  frame.symm.isClosedEmbedding.locallyCompactSpace

instance : SigmaFinite baseSpin := by
  change SigmaFinite ((Real.toNNReal (1/2)) • (volume : Measure (ℍ × Turn)))
  infer_instance

instance : SigmaFinite slHaar := frame.toMeasurableEquiv.measurableEmbedding.sigmaFinite_map

instance : IsFiniteMeasureOnCompacts baseSpin := by
  change IsFiniteMeasureOnCompacts ((Real.toNNReal (1/2)) • (volume : Measure (ℍ × Turn)))
  infer_instance

instance : IsFiniteMeasureOnCompacts slHaar :=
  Measure.IsFiniteMeasureOnCompacts.map baseSpin frame

instance : NeZero slHaar := by
  constructor
  intro he
  have h := realDomain_mass
  rw [he, FunLike.coe_zero, Pi.zero_apply] at h
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < π^2/6)).ne h

instance : slHaar.IsHaarMeasure := ⟨⟩

abbrev Four (R : Type) [CommRing R] := Fin 4 → SL(2,R)

def fourHaar : Measure (Four ℝ) := Measure.pi (fun _ => slHaar)

def fourDomain : Set (Four ℝ) := univ.pi (fun _ => realDomain)

theorem measurable_fourDomain : MeasurableSet fourDomain :=
  MeasurableSet.pi countable_univ (fun _ _ => realDomain_measurable)

theorem four_preserves (γ : Four ℤ) :
    MeasurePreserving (fun g : Four ℝ => γ • g) fourHaar fourHaar :=
  measurePreserving_pi (fun _ => slHaar) (fun _ => slHaar) (fun i => modular_preserves (γ i))

scoped instance : MeasurableConstSMul (Four ℤ) (Four ℝ) :=
  ⟨fun γ => (four_preserves γ).measurable⟩

instance : SMulInvariantMeasure (Four ℤ) (Four ℝ) fourHaar :=
  ⟨fun γ _ hs => (four_preserves γ).measure_preimage hs.nullMeasurableSet⟩

instance : SigmaFinite fourHaar := by unfold fourHaar; infer_instance

theorem four_fundamental : IsFundamentalDomain (Four ℤ) fourDomain fourHaar := by
  refine IsFundamentalDomain.mk'' measurable_fourDomain.nullMeasurableSet ?_ ?_
    (fun γ => (four_preserves γ).quasiMeasurePreserving)
  · refine Filter.Eventually.of_forall fun g => ?_
    choose γ hγ using fun i => translate_cover (g i)
    exact ⟨γ, fun i _ => hγ i⟩
  · intro γ hγ
    obtain ⟨i,hi⟩ : ∃ i, γ i ≠ 1 :=
      by_contra fun h => hγ (funext fun i => by_contra fun hi => h ⟨i,hi⟩)
    have hb : AEDisjoint slHaar (γ i • realDomain) ((1 : SL(2,ℤ)) • realDomain) := modular_domain.aedisjoint hi
    rw [one_smul] at hb
    refine measure_mono_null ?_ (Measure.pi_eval_preimage_null (fun _ : Fin 4 => slHaar)
      (i := i) hb)
    intro g hg
    refine ⟨mem_smul_set_iff_inv_smul_mem.mpr ?_, hg.2 i (mem_univ _)⟩
    exact (mem_smul_set_iff_inv_smul_mem.mp hg.1) i (mem_univ _)

theorem four_mass : fourHaar fourDomain = ENNReal.ofReal groupReal := by
  rw [fourHaar, fourDomain, Measure.pi_pi, groupReal_eq, ENNReal.ofReal_pow (by positivity)]
  simp [realDomain_mass]

theorem four_covolume : covolume (Four ℤ) (Four ℝ) fourHaar = ENNReal.ofReal groupReal := by
  rw [four_fundamental.covolume_eq_volume fourHaar, four_mass]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.four_covolume
