import ComparisonLocal
import ComparisonAdelicHaar
import Coverage
import JacobianSmooth
import LocalLiftWeight

/-! # The local label tests on the integral tensor lattice

A single residue class modulo m specifies a cylinder of precision vₚ(m).
This condition includes integrality even when vₚ(m) vanishes. In particular
we can evaluate the mask at 2 and 3 without reducing a rational function
with noninvertible denominator. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor
open LocalLift Coverage

variable {m : ℕ} (u : Quad m) (p : ℕ) [hp : Fact p.Prime]

def labelCell : Set (Fin 4 → ℤ_[p]) :=
  PadicCell.reduce (m.factorization p) ⁻¹'
    {Jacobian.labels (project (p^m.factorization p) u)}

def splitCell : Set (Fin 4 → ℤ_[p]) :=
  ⋃ v ∈ Witness.splitGood p, labelCell v p

theorem label_clopen : IsClopen (labelCell u p) := by
  unfold labelCell
  let n := m.factorization p
  obtain ⟨y,hy⟩ := PadicCell.onto (I:=Fin 4) (p:=p) n (Jacobian.labels (project (p^n) u))
  rw [←hy, PadicCell.fibre]
  refine isClopen_iInter_of_finite (fun i => ?_)
  have h : (p:ℝ)^(-(n:ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hc := (IsUltrametricDist.isClopen_closedBall (y i) h).preimage
    (continuous_apply (A:=fun _ : Fin 4 => ℤ_[p]) i)
  simpa only [Metric.closedBall, dist_eq_norm, Set.preimage_ofPred_eq] using hc

theorem split_clopen : IsClopen (splitCell p) :=
  isClopen_biUnion_finset (fun v _ => label_clopen v p)

theorem label_mass : (PadicBox.μ p (Fin 4)).real (labelCell u p) =
    1 / ((p^(m.factorization p) : ℕ) : ℝ)^4 := by
  rw [labelCell, PadicCell.mass, Fintype.card_fin]

theorem labels_injective {K : Type} : Function.Injective (Jacobian.labels (K:=K)) := by
  intro a b h
  exact Prod.ext (congrFun h 0)
    (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3)))

theorem label_disjoint {v w : Quad p} (hne : v ≠ w) :
    Disjoint (labelCell v p) (labelCell w p) := by
  refine Set.disjoint_left.mpr fun x hx hy => hne ?_
  have h : project (p ^ p.factorization p) v = project (p ^ p.factorization p) w :=
    labels_injective (Eq.trans (Eq.symm hx) hy)
  rw [hp.out.factorization_self,pow_one] at h
  have he (a : Quad p) : project p a = a := by simp [project]
  rwa [he,he] at h

theorem split_mass : (PadicBox.μ p (Fin 4)).real (splitCell p) =
    ((Witness.splitGood p).card : ℝ) / (p:ℝ)^4 := by
  rw [splitCell,measureReal_biUnion_finset (fun _ _ _ _ h => label_disjoint _ h)
    (fun v _ => (label_clopen v p).isClosed.measurableSet)]
  simp only [label_mass,hp.out.factorization_self,pow_one,Finset.sum_const,nsmul_eq_mul]
  ring

/-- Enter the local field after testing integrality and congruence on its integers. -/
def includeLabel (w : Fin 4 → ℤ_[p]) : Fin 4 → ℚ_[p] := fun i => w i

theorem include_injective : Function.Injective (includeLabel p) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem include_clopen {S : Set (Fin 4 → ℤ_[p])} (hs : IsClopen S) :
    IsClopen (includeLabel p '' S) := by
  have hc : Continuous (includeLabel p) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have ho : IsOpenMap (includeLabel p) := IsOpenMap.piMap
    (f := fun _ : Fin 4 => ((↑) : ℤ_[p] → ℚ_[p]))
    (fun _ => PadicInt.isOpenEmbedding_coe.isOpenMap) (by simp [Filter.cofinite_eq_bot])
  exact ⟨(hs.isClosed.isCompact.image hc).isClosed,ho _ hs.isOpen⟩

/-- The four undilated invariants. The division is in the field, before masking. -/
def readLabel {K : Type} [Field K] (B : Orbit.Mat K) : Fin 4 → K :=
  Jacobian.labels (Orbit.dilate (4:K)⁻¹ (Orbit.label B))

theorem readLabel_continuous {K : Type} [NontriviallyNormedField K] :
    Continuous (readLabel (K:=K)) := by
  have ha : Continuous (Jacobian.invariant (K:=K)) :=
    continuous_iff_continuousAt.mpr fun z => (Jacobian.analytic_invariant z).continuousAt
  have hp' : Continuous (Jacobian.pack (K:=K)) :=
    continuous_pi fun i => by simp only [Jacobian.pack_apply]; fun_prop
  have hl : Continuous (fun B : Orbit.Mat K => Jacobian.labels (Orbit.label B)) := by
    simpa only [Function.comp_def, Jacobian.invariant_pack] using ha.comp hp'
  have hc (i : Fin 4) := (continuous_apply i).comp hl
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul (hc 0)
  · exact continuous_const.mul (hc 1)
  · exact continuous_const.mul (hc 2)
  · exact continuous_const.mul (hc 3)

def labelMask : Set (Slots → ℤ_[p]) :=
  (readLabel ∘ padicMatrix) ⁻¹' (includeLabel p '' labelCell u p)

def splitMask : Set (Slots → ℤ_[p]) :=
  (readLabel ∘ padicMatrix) ⁻¹' (includeLabel p '' splitCell p)

theorem mask_clopen : IsClopen (labelMask u p) :=
  (include_clopen _ (label_clopen u p)).preimage
    (readLabel_continuous.comp continuous_padicMatrix)

theorem split_mask_clopen : IsClopen (splitMask p) :=
  (include_clopen _ (split_clopen p)).preimage
    (readLabel_continuous.comp continuous_padicMatrix)

end TwoMarked.Comparison.Tensor
