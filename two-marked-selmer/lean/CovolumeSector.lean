import CovolumeCoordinates

/-!
# A disjoint four-chart atlas for SL₂(ℝ)

One of a, −a, −c, c is positive in the first column (a,c). Select the
first such entry in that order by a signed quarter turn on the left.
This includes the codimension-one seam a=0.
-/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixGroups
namespace TwoMarked.Covolume

def sectorTag (g : SL(2,ℝ)) : Fin 4 :=
  if 0 < g.val 0 0 then 0 else if g.val 0 0 < 0 then 1 else if g.val 1 0 < 0 then 2 else 3

def sectorCenter (i : Fin 4) : SL(2,ℝ) := (![1,-1,rotate,-rotate] i)⁻¹

def positive : Set Triple := {z | 0 < 1 + z 0}

theorem measurable_positive : MeasurableSet positive :=
  (isOpen_lt continuous_const (by fun_prop : Continuous (fun z : Triple => 1+z 0))).measurableSet

theorem sectorTag_measurable : Measurable sectorTag := by
  have h (i j : Fin 2) : Measurable (fun g : SL(2,ℝ) => g.val i j) :=
    (show Continuous (fun g : SL(2,ℝ) => g.val i j) from continuous_subtype_val.matrix_elem _ _).measurable
  unfold sectorTag
  exact Measurable.ite (measurableSet_lt measurable_const (h _ _)) measurable_const
    (Measurable.ite (measurableSet_lt (h _ _) measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt (h _ _) measurable_const) measurable_const measurable_const))

theorem sector_positive (g : SL(2,ℝ)) :
    0 < ((sectorCenter (sectorTag g))⁻¹ * g).val 0 0 := by
  rw [sectorCenter,inv_inv,sectorTag]
  split
  · simpa
  split
  · simpa
  split
  · change 0 < (!![(0:ℝ),-1;1,0] * g.val) 0 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two]
  · have hg := g.property
    rw [Matrix.det_fin_two] at hg
    have hz : g.val 0 0 = 0 := by linarith
    have hn : g.val 1 0 ≠ 0 := by intro h; rw [h,hz] at hg; norm_num at hg
    have hp : 0 < g.val 1 0 := by grind
    change 0 < (-!![(0:ℝ),-1;1,0] * g.val) 0 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using hp

theorem coords_cover (g : SL(2,ℝ)) :
    g ∈ slCoords (sectorCenter (sectorTag g)) '' positive := by
  let r := sectorCenter (sectorTag g)
  let m := r⁻¹ * g
  have hm : 0 < m.val 0 0 := sector_positive g
  have hu : 1 + Jacobian.unchart m.val 0 = m.val 0 0 := by simp [Jacobian.unchart]
  refine ⟨Jacobian.unchart m.val,by change 0 < 1 + Jacobian.unchart m.val 0; rw [hu]; exact hm,?_⟩
  change r * slChart _ = g
  rw [← eq_inv_mul_iff_mul_eq]
  apply Subtype.ext
  erw [chart_val (show 1 + Jacobian.unchart m.val 0 ≠ 0 from hu.symm ▸ hm.ne'),
    Jacobian.chart_unchart hm.ne' m.property]

end TwoMarked.Covolume
