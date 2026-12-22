import CovolumeSector
import CovolumePacket

/-!
# A disjoint atlas of measure-preserving real packet coordinates
-/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixGroups ENNReal
namespace TwoMarked.Covolume

abbrev Sector := Fin 4 → Fin 4
abbrev RealIndex := Signs × Sector

def sectorOf (g : Four ℝ) : Sector := sectorTag ∘ g
def centerOf (j : Sector) : Four ℝ := sectorCenter ∘ j
def standard : Set Parameters := univ.pi (fun _ => positive)
def rangeFour (j : Sector) := sectorOf ⁻¹' {j}
def sourceFour (j : Sector) : Set Parameters :=
  fourCoords (centerOf j) ⁻¹' rangeFour j ∩ standard

theorem measurable_rangeFour (j : Sector) : MeasurableSet (rangeFour j) := by
  have h : Measurable sectorOf :=
    Measurable.of_eval fun i => sectorTag_measurable.comp (measurable_pi_apply i)
  exact h (measurableSet_singleton _)

theorem rangeFour_subset (j : Sector) : rangeFour j ⊆ fourCoords (centerOf j) '' standard := by
  rintro g (hj : sectorOf g = j)
  subst j
  have h (i : Fin 4) := coords_cover (g i)
  choose z hz he using h
  exact ⟨z,fun i _ => hz i,funext he⟩

theorem preserve_standard (j : Sector) :
    MeasurePreserving (fourCoords (centerOf j)) (volume.restrict standard)
      (fourHaar.restrict (fourCoords (centerOf j) '' standard)) :=
  four_coords_preserves _ measurable_positive fun _ h => h

theorem preserve_sourceFour (j : Sector) :
    MeasurePreserving (fourCoords (centerOf j)) (volume.restrict (sourceFour j))
      (fourHaar.restrict (rangeFour j)) := by
  have h := (preserve_standard j).restrict_preimage (measurable_rangeFour j)
  rw [Measure.restrict_restrict_of_subset (rangeFour_subset j),
    Measure.restrict_restrict ((preserve_standard j).measurable (measurable_rangeFour j))] at h
  exact h

def realCell (k : RealIndex) : Set Packet := {k.1} ×ˢ rangeFour k.2
def realSource (k : RealIndex) : Set Parameters := sourceFour k.2
def realCoord (k : RealIndex) (z : Parameters) : Packet :=
  (k.1, fourCoords (centerOf k.2) z)

theorem realSource_measurable (k : RealIndex) : MeasurableSet (realSource k) :=
  ((preserve_standard k.2).measurable (measurable_rangeFour k.2)).inter
    (MeasurableSet.univ_pi fun _ => measurable_positive)

theorem realCell_measurable (k : RealIndex) : MeasurableSet (realCell k) :=
  (measurableSet_singleton _).prod (measurable_rangeFour k.2)

theorem realSource_positive {k : RealIndex} {z : Parameters} (hz : z ∈ realSource k)
    (i : Fin 4) : 0 < 1 + z i 0 := hz.2 i (mem_univ _)

theorem real_preserves (k : RealIndex) :
    MeasurePreserving (realCoord k) (volume.restrict (realSource k))
      (packetHaar.restrict (realCell k)) := by
  have h : MeasurePreserving (Prod.mk k.1) (fourHaar.restrict (rangeFour k.2))
      (packetHaar.restrict (realCell k)) := by
    refine ⟨measurable_const.prodMk measurable_id,?_⟩
    rw [realCell, packetHaar, ← Measure.prod_restrict,
      Measure.restrict_singleton, Measure.count_singleton, one_smul,Measure.dirac_prod]
  exact h.comp (preserve_sourceFour k.2)

theorem real_bijective (k : RealIndex) : BijOn (realCoord k) (realSource k) (realCell k) := by
  refine ⟨fun _ hz => ⟨rfl,hz.1⟩,?_,?_⟩
  · intro z hz w hw he
    funext i
    apply chart_injective (realSource_positive hz i) (realSource_positive hw i)
    exact mul_left_cancel (congrFun (congrArg Prod.snd he) i)
  · rintro ⟨u,g⟩ ⟨(hu : u = k.1),hg⟩
    obtain ⟨z,hz,rfl⟩ := rangeFour_subset k.2 hg
    exact ⟨z,⟨hg,hz⟩,Prod.ext hu.symm rfl⟩

theorem real_disjoint : Pairwise (Function.onFun Disjoint realCell) := by
  intro j k hne
  apply disjoint_left.mpr
  rintro ⟨u,g⟩ ⟨(hu : u = j.1),(hg : sectorOf g = j.2)⟩
    ⟨(hv : u = k.1),(hh : sectorOf g = k.2)⟩
  exact hne (Prod.ext (hu.symm.trans hv) (hg.symm.trans hh))

theorem real_cover : (⋃ k, realCell k) = univ := by
  refine eq_univ_iff_forall.mpr ?_
  rintro ⟨u,g⟩
  exact mem_iUnion.mpr ⟨(u,sectorOf g),rfl,rfl⟩

theorem real_integral {F : Packet → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂packetHaar) = ∑ k : RealIndex, ∫⁻ z in realSource k, F (realCoord k z) := by
  have h := lintegral_iUnion (μ := packetHaar) realCell_measurable real_disjoint F
  rw [real_cover,Measure.restrict_univ,tsum_fintype] at h
  rw [h]
  exact Finset.sum_congr rfl (fun k _ => ((real_preserves k).lintegral_comp hF).symm)

end TwoMarked.Covolume
