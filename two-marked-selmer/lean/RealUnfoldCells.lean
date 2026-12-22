import RealUnfoldFibre
import CovolumeAtlas
import JacobianCoordinates
import JacobianTranslate
import JacobianFamily

/-! # From parameters to labels and a real packet

Reindex the chart variables, then translate each disjoint group sector.
The resulting map gives the same tensor as the translated Jacobian chart. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit Covolume RealCount Jacobian

abbrev X := V ℝ
def center (k : RealIndex) : G' ℝ := packetPoint (k.1,centerOf k.2)
def inputs (k : RealIndex) (A : Set Labels) := source (realSource k) A
def point (k : RealIndex) (v : X) : Labels × Packet := (y v,realCoord k (z v))

theorem center_eq (k : RealIndex) {v : X} (hv : z v ∈ realSource k) :
    (packetPoint (realCoord k (z v))).val = (center k).val * group v := by
  have he : liftFour (fourCoords (centerOf k.2) (z v)) =
      liftFour (centerOf k.2) * liftFour (slChart ∘ z v) := rfl
  change (realCast (step k.1) * liftFour (fourCoords (centerOf k.2) (z v))).val = _
  rw [he, ← mul_assoc, G'.val_mul]
  congr 1
  funext i
  exact chart_val (realSource_positive hv i).ne'

theorem point_measure (k : RealIndex) {A : Set Labels} (ha : MeasurableSet A) :
    MeasurePreserving (point k) (volume.restrict (inputs k A))
      ((volume.restrict A).prod (packetHaar.restrict (realCell k))) := by
  have h := real_coordinates.restrict_preimage ((realSource_measurable k).prod ha)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact Measure.measurePreserving_swap.comp
    (((real_preserves k).prod (MeasurePreserving.id (volume.restrict A))).comp h)

theorem inputs_measurable (k : RealIndex) {A : Set Labels} (ha : MeasurableSet A) :
    MeasurableSet (inputs k A) := source_measurable (realSource_measurable k) ha

namespace Branch
variable {U : Set Tensor} (b : Branch U)

def eval (q : Labels × Packet) : Tensor := packetAction (b.σ q.1) q.2
def chart (k : RealIndex) : X → X := translated (center k).val (pack ∘ b.σ)
def domain (k : RealIndex) : Set X := inputs k b.A

theorem chart_point {k : RealIndex} {v : X} (hv : v ∈ b.domain k) :
    b.chart k v = pack (b.eval (point k v)) := by
  rw [chart,translated,packedAct_apply,parameter,Function.comp_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  change _ = pack (transform (packetPoint (realCoord k (z v))).val (b.σ (y v)))
  rw [center_eq k hv.1,transform_mul]

def chartFibre (v : X) := Area.fibre b.chart b.domain v

theorem fibre_bijective (v : X) :
    BijOn (fun p : RealIndex × X => point p.1 p.2)
      (b.chartFibre v) (b.fibre (pack.symm v)) := by
  constructor
  · rintro ⟨k,x⟩ ⟨hx,h⟩
    refine ⟨hx.2,?_⟩
    have he : b.chart k x = v := h
    rw [b.chart_point hx] at he
    exact (LinearEquiv.eq_symm_apply _).mpr he
  constructor
  · rintro ⟨k,x⟩ ⟨hx,_⟩ ⟨l,y'⟩ ⟨hy,_⟩ he
    have h1 : y x = y y' := congrArg Prod.fst he
    have h2 : realCoord k (z x) = realCoord l (z y') := congrArg Prod.snd he
    have hkl : k = l := by
      by_contra hn
      apply disjoint_left.mp (real_disjoint hn) ((real_bijective k).mapsTo hx.1)
      rw [h2]
      exact (real_bijective l).mapsTo hy.1
    subst l
    have hz := (real_bijective k).injOn hx.1 hy.1 h2
    exact Prod.ext rfl (coordinates.injective (Prod.ext hz h1))
  · rintro ⟨a,t⟩ ⟨ha,ht⟩
    have h : t ∈ ⋃ k, realCell k := real_cover.symm ▸ mem_univ _
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨u,hu,rfl⟩ := (real_bijective k).surjOn hk

    have hu' : Jacobian.join u a ∈ b.domain k := ⟨hu,ha⟩
    refine ⟨(k,Jacobian.join u a), ⟨hu',?_⟩,rfl⟩
    exact (b.chart_point hu').trans ((LinearEquiv.eq_symm_apply _).mp ht)

theorem fibre_eq (v : X) :
    (Area.fibre b.chart b.domain v).encard = (b.fibre (pack.symm v)).encard :=
  encard_congr ((b.fibre_bijective v).equiv _)

def Analytic : Prop :=
  ∀ a ∈ b.A, AnalyticAt ℝ (pack ∘ b.σ) a ∧ Regular (b.σ a) ∧
    ∀ᶠ c in 𝓝 a, invariant (pack (b.σ c)) = scale 4 c

theorem scales (hb : b.Analytic) (k : RealIndex) :
    Area.Scales volume volume (b.chart k) (b.domain k) (ENNReal.ofReal ‖48 * (4:ℝ)^8‖) := by
  refine real_chart volume (center k).property (by norm_num : (4:ℝ) ≠ 0) ?_
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hb (y x) hx.2
  exact ⟨fun i => (realSource_positive hx.1 i).ne',h1,
    by simpa only [Function.comp_apply,LinearEquiv.symm_apply_apply] using h2,h3⟩

end Branch
end TwoMarked.RealUnfold
