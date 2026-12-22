import RealUnfoldPacket
import WitnessReal

/-! # Integrating over countably many real branches

Branches can overlap in the label space. Their weighted label multiplicity
is integrated as a sum, so the constant from real doubling enters once. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit Covolume RealCount

structure Branch (U : Set Tensor) where
  A : Set Labels
  σ : Labels → Tensor
  e : ℕ
  pos : 0 < e
  meas : MeasurableSet A
  cont : ContinuousOn σ A
  maps : ∀ a ∈ A, ∀ x, packetAction (σ a) x ∈ U

variable {U : Set Tensor}

namespace Branch
variable (b : Branch U)

def amount (n : ℕ) : ℝ≥0∞ := ∫⁻ a in b.A, mass U (b.σ a) n

def contribution (a : Labels) : ℝ≥0∞ :=
  b.A.indicator (fun _ => (b.e : ℝ≥0∞)⁻¹) a

theorem smooth (hs : ∀ B ∈ U, Smooth B) {a : Labels} (ha : a ∈ b.A) :
    Smooth (b.σ a) := by
  obtain ⟨x,hx⟩ := cover_surjective 1
  have he : packetAction (b.σ a) x = b.σ a := by
    change packetPoint x • _ = _
    rw [← project_smul, show project (packetPoint x) = 1 from hx,one_smul]
  exact he ▸ hs _ (b.maps a ha x)

theorem monotone (hs : ∀ B ∈ U, Smooth B) : Monotone b.amount := by
  intro n m h
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem b.meas] with a ha
  exact mass_mono (b.smooth hs ha) (b.maps a ha) h

theorem measurable_contribution : Measurable b.contribution :=
  measurable_const.indicator b.meas

theorem sup (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B) :
    (⨆ n, b.amount n) = ENNReal.ofReal groupReal * volume b.A := by
  unfold amount
  have hmea (n : ℕ) : AEMeasurable (fun a => mass U (b.σ a) n) (volume.restrict b.A) :=
    (measurable_mass hm hs n).comp_aemeasurable (b.cont.aemeasurable b.meas)
  have hmono : ∀ᵐ a ∂volume.restrict b.A, Monotone fun n => mass U (b.σ a) n := by
    filter_upwards [ae_restrict_mem b.meas] with a ha
    exact mass_mono (b.smooth hs ha) (b.maps a ha)
  rw [← lintegral_iSup' hmea hmono, ← setLIntegral_const]
  exact setLIntegral_congr_fun b.meas fun a ha => mass_iSup (b.smooth hs ha) (b.maps a ha)

end Branch

variable {ι : Type} [Countable ι] (f : ι → Branch U)

theorem sup_tsum {a : ℕ → ι → ℝ≥0∞} (h : ∀ i, Monotone fun n => a n i) :
    (⨆ n, ∑' i, a n i) = ∑' i, ⨆ n, a n i := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  simp_rw [← lintegral_count]
  exact (lintegral_iSup (fun _ => measurable_of_countable _) (fun _ _ hm i => h i hm)).symm

def branches (n : ℕ) : ℝ≥0∞ :=
  ∑' i, ((f i).e : ℝ≥0∞)⁻¹ * (f i).amount n

theorem branches_limit (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B) :
    Tendsto (branches f) atTop
      (𝓝 (ENNReal.ofReal groupReal * ∫⁻ a, ∑' i, (f i).contribution a)) := by
  have hmono (i) : Monotone (fun n => ((f i).e : ℝ≥0∞)⁻¹ * (f i).amount n) :=
    fun _ _ h => mul_le_mul_right ((f i).monotone hs h) _
  have hm' : Monotone (branches f) := fun _ _ h => tsum_le_tsum fun i => hmono i h
  convert tendsto_atTop_iSup hm' using 2
  unfold branches
  rw [sup_tsum hmono, lintegral_tsum (fun i => (f i).measurable_contribution.aemeasurable),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← ENNReal.mul_iSup, (f i).sup hm hs]
  simp only [Branch.contribution]
  rw [lintegral_indicator (f i).meas,setLIntegral_const,mul_left_comm]

abbrev Active (a : Labels) := {i : ι // a ∈ (f i).A}

omit [Countable ι] in
theorem half {a : Labels} {e : ℕ} (he : ∀ i, a ∈ (f i).A → (f i).e = e)
    (hpos : 0 < e) (hc : 2 * Nat.card (Active f a) = e) :
    ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹ := by
  have hp : 0 < Nat.card (Active f a) := by omega
  have : Finite (Active f a) := Nat.finite_of_card_ne_zero hp.ne'
  have hf : {i | a ∈ (f i).A}.Finite := Set.toFinite _
  have hmem (i : ι) : i ∈ hf.toFinset ↔ a ∈ (f i).A := hf.mem_toFinset
  rw [tsum_eq_sum (f := fun i => (f i).contribution a) (s := hf.toFinset) (fun i hi =>
    Set.indicator_of_notMem (mt (hmem i).mpr hi) _)]
  rw [Finset.sum_congr rfl (g := fun _ => (e : ℝ≥0∞)⁻¹) (fun i hi => by
    rw [Branch.contribution,indicator_of_mem ((hmem i).mp hi), he i ((hmem i).mp hi)]),
    Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq]
  change (Nat.card (Active f a) : ℝ≥0∞) * (e : ℝ≥0∞)⁻¹ = _
  rw [← hc, Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)), mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast hp.ne') (by finiteness), mul_one]

omit [Countable ι] in
theorem half_of_elliptic {a : Labels} (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (he : ∀ i, a ∈ (f i).A → (f i).e = Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2))
    (hc : Nat.card (Active f a) = Nat.card (W.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range)) :
    ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨_,_,h⟩ := Witness.real_formula W
  exact half f he Nat.card_pos (by rw [hc]; exact h)

theorem total_branches {L : Set Labels} (hL : MeasurableSet L)
    (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B)
    (ha : ∀ i, (f i).A ⊆ L)
    (hd : ∀ᵐ a ∂volume.restrict L, ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹) :
    Tendsto (branches f) atTop
      (𝓝 (ENNReal.ofReal groupReal * ((2 : ℝ≥0∞)⁻¹ * volume L))) := by
  have he : (∫⁻ a, ∑' i, (f i).contribution a) =
      (2 : ℝ≥0∞)⁻¹ * volume L := by
    rw [← setLIntegral_const, ← lintegral_indicator hL]
    apply lintegral_congr_ae
    filter_upwards [(ae_restrict_iff' hL).mp hd] with a h
    by_cases hmem : a ∈ L
    · rw [indicator_of_mem hmem, h hmem]
    rw [indicator_of_notMem hmem]
    have hz (i : ι) : (f i).contribution a = 0 := indicator_of_notMem (show a ∉ (f i).A from fun h => hmem (ha i h)) _
    simp_rw [hz, tsum_zero]
  rw [← he]
  exact branches_limit f hm hs

end TwoMarked.RealUnfold
