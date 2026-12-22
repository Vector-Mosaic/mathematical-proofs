import GlueChartFibre
import CovolumeLocal
import JacobianTransfer

/-! # Volume of a full integral orbit branch

Each of the m cosets uses all compact group charts. Their total volume
is m times the compact group volume, while the geometric multiplicity
of the map is the local stabilizer order e. These numbers enter on
opposite sides of the area identity.
-/
noncomputable section
open MeasureTheory TwoMarked.Orbit TwoMarked.Jacobian TwoMarked.SectionAtlas
open TwoMarked.Covolume TwoMarked.Comparison
open scoped ENNReal TwoMarked.Jacobian.PadicVolume TwoMarked.Comparison.PadicBox
namespace TwoMarked.Glue.Packet

variable {p : ℕ} [Fact p.Prime] {P : Patch ℚ_[p]} {i : Fin P.n}
  {A : Set (Y ℚ_[p])} {Q : Set (LocalCoset p)}

theorem represents_local (p : ℕ) [Fact p.Prime] :
    Represents (localCenter p) (localCoord p) := by
  intro k u B
  rw [localCoord_apply, project_smul, mul_smul, G'.smul_def (localLift _ _),
    show (localLift p u).val = _ from funext (localLift_val p u)]

theorem Jacobian_p (p : ℕ) [Fact p.Prime] :
    ‖48 * (4 : ℚ_[p])^8‖ = (padicNorm p (48 * 4^8) : ℝ) := by
  rw [← Padic.eq_padicNorm]
  push_cast
  rfl

theorem volume_nonneg (p : ℕ) [Fact p.Prime] : 0 ≤ groupLocal p := by
  rw [← local_index_volume]
  unfold PadicVolume.radius
  positivity

theorem source_volume (hf : Q.Finite) (hA : MeasurableSet A) :
    (∑' _ : ↥Q × LocalIndex p, coordMeasure (PadicVolume.scalar p) Col
      (source (localSource p) A)).toReal =
      (Q.ncard : ℝ) * groupLocal p * (coordMeasure (PadicVolume.scalar p) (Fin 4)).real A := by
  let := hf.fintype
  have hs : coordMeasure (PadicVolume.scalar p) Col (source (localSource p) A) =
      localParamMeasure p (localSource p) * coordMeasure (PadicVolume.scalar p) (Fin 4) A :=
    source_measure _ (localSource_measurable p) hA
  rw [tsum_fintype,Fintype.sum_prod_type]
  simp_rw [hs, ← Finset.sum_mul,local_volume]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (volume_nonneg p)]
  rfl

theorem field_charts (hs : ∀ a ∈ A, P.At a) (hA : MeasurableSet A)
    (hp : 0 < P.e) (hf : Q.Finite) (hq : ∀ a ∈ A, choices (P.rep i a) = Q) :
    MeasurableSet (saturation P i A) ∧
      (coordMeasure (PadicVolume.scalar p) Col).real (saturation P i A) * (P.e : ℝ) =
        ((padicNorm p (48 * 4^8) : ℝ) * groupLocal p) * (Q.ncard : ℝ) *
          (coordMeasure (PadicVolume.scalar p) (Fin 4)).real A := by
  let := hf.fintype
  have hv : ∀ u ∈ localSource p, ∀ i, 1 + u i 0 ≠ 0 :=
    fun u hu => localSource_nonzero p ⟨u,hu⟩
  have hmap := chart_scales (localCenter p) (Q := Q) (PadicVolume.scalar p) hv hs i
  have hm := source_measurable (localSource_measurable p) hA
  have ht : MeasurableSet (saturation P i A) := by
    rw [saturation_union (represents_local p) hs hq]
    exact MeasurableSet.iUnion fun k => (hmap k).image hm
  refine ⟨ht,?_⟩
  have he := Area.charts_real hmap (fun _ => hm) ht
    (Filter.Eventually.of_forall (encard_fibre (represents_local p) hs hq hp))
  rw [ENNReal.toReal_ofReal (norm_nonneg _),Jacobian_p,source_volume hf hA] at he
  rw [he]
  ring

theorem entry_integral (w : V ℚ_[p]) (hw : w ∈ saturation P i A) (t : Col) :
    ‖w t‖ ≤ 1 := by
  have h := hw.1 (pos t).1 (pos t).2
  simpa using h

theorem charts (hs : ∀ a ∈ A, P.At a) (hA : MeasurableSet A) (hu : ∀ a ∈ A, ∀ j, ‖a j‖ ≤ 1)
    (hp : 0 < P.e) (hf : Q.Finite) (hq : ∀ a ∈ A, choices (P.rep i a) = Q) :
    MeasurableSet (saturation P i A) ∧
      (PadicBox.μ p Idx).real ((fun x => PadicVolume.inclusion p Col (x ∘ pos)) ⁻¹'
        saturation P i A) * (P.e : ℝ) =
        ((padicNorm p (48 * 4^8) : ℝ) * groupLocal p) * (Q.ncard : ℝ) *
          (PadicBox.μ p (Fin 4)).real (PadicVolume.inclusion p (Fin 4) ⁻¹' A) := by
  obtain ⟨ht,he⟩ := field_charts hs hA hp hf hq
  rw [PadicVolume.transfer p pos ht (PadicVolume.subset_unit p entry_integral),
    PadicVolume.transfer p (Equiv.refl _) hA (PadicVolume.subset_unit p hu)] at he
  exact ⟨ht,he⟩

end TwoMarked.Glue.Packet

#print axioms TwoMarked.Glue.Packet.charts

