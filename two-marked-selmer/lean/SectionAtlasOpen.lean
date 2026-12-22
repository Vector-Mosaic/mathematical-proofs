import SectionAtlas
import GlueRegular

/-!
# The saturation of one analytic branch is open

At every point in the orbit, use the translated chart. Its derivative has
determinant 48·4⁸, so the image of any neighborhood is again a neighborhood.
The invariant recovers the four undilated coordinates.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

theorem labels_params (a : Y K) : labels (params a) = scale 4 a := by
  funext i
  fin_cases i <;> rfl

theorem label_iff {B : Mat K} {a : Y K} :
    invariant (pack B) = scale 4 a ↔ label B = params a := by
  rw [invariant_pack]
  constructor
  · intro h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3)))
  · intro h
    rw [h,labels_params]

omit [CompleteSpace K] in
theorem pack_continuous : Continuous (pack (K := K)) :=
  continuous_pi fun i => by simp only [pack_apply]; fun_prop

omit [CompleteSpace K] in
theorem unpack_continuous : Continuous (pack (K := K)).symm :=
  continuous_matrix fun i j => by simp only [unpack_apply]; fun_prop

theorem branch {a : Y K} {B : Mat K} (hr : Regular B) (he : invariant (pack B) = scale 4 a) :
    ∃ σ : Y K → V K, σ a = pack B ∧ ∀ᶠ b in 𝓝 a,
      AnalyticAt K σ b ∧ invariant (σ b) = scale 4 b := by
  obtain ⟨σ,hs,hσ⟩ := local_section hr
  rw [he] at hs hσ
  refine ⟨σ ∘ scale 4,hs,?_⟩
  filter_upwards [(scale (4 : K)).continuous.continuousAt.tendsto.eventually hσ] with b h
  exact ⟨h.1.comp ((scale (4 : K)).analyticAt b),h.2⟩

def center (a : Y K) : V K := Sum.elim (fun _ => 0) a

omit [CompleteSpace K] in
theorem valid_center (a : Y K) : Valid (center a) := by
  simp [Valid,z,center]

omit [CompleteSpace K] in
theorem group_center (a : Y K) : group (center a) = 1 := by
  ext i j k
  fin_cases j <;> fin_cases k <;> simp [group,chart,z,center]

omit [CompleteSpace K] in
theorem valid_near {v : V K} (hv : Valid v) : ∀ᶠ w in 𝓝 v, Valid w := by
  rw [show Valid (K:=K) = fun w => ∀ i, 1 + z w i 0 ≠ 0 from rfl,eventually_all]
  intro i
  exact (show Continuous (fun w : V K => 1 + z w i 0) by unfold z; fun_prop).continuousAt.eventually_ne (hv i)

theorem translated_action (σ : Y K → V K) (g : G' K) {v : V K} (hv : Valid v) :
    translated g.val σ v =
      pack ((project g * project ⟨group v,group_factor hv⟩) • pack.symm (σ (y v))) := by
  rw [translated,Glue.Packet.packed_action,parameter,LinearEquiv.symm_apply_apply,
    mul_smul,project_smul,project_smul]
  rfl

theorem translated_center (σ : Y K → V K) (g : G' K) (a : Y K) :
    translated g.val σ (center a) = pack (project g • pack.symm (σ a)) := by
  have he : (⟨group (center a),group_factor (valid_center a)⟩ : G' K) = 1 :=
    G'.ext (group_center a)
  rw [translated_action σ g (valid_center a),he,map_one,mul_one]
  rfl

variable [CharZero K]
theorem translated_open (g : G' K) {σ : Y K → V K} {a : Y K}
    (ha : AnalyticAt K σ a) (hr : Regular (pack.symm (σ a)))
    (he : ∀ᶠ b in 𝓝 a, invariant (σ b) = scale 4 b) :
    Filter.map (translated g.val σ) (𝓝 (center a)) =
      𝓝 (pack (project g • pack.symm (σ a))) := by
  have h := translated_strict g.val (σ:=σ) (valid_center a) ha
  have hd : IsUnit (LinearMap.det (fderiv K (translated g.val σ) (center a)).toLinearMap) := by
    rw [translated_det g.property (valid_center a) ha hr he]
    norm_num
  rw [← translated_center]
  apply h.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro x
  obtain ⟨w,hw⟩ := (LinearMap.equivOfIsUnitDet hd).surjective x
  exact ⟨w,(LinearMap.equivOfIsUnitDet_apply hd w).symm.trans hw⟩

theorem orbit_near {σ : Y K → V K} {a : Y K} (ha : AnalyticAt K σ a)
    (hr : Regular (pack.symm (σ a))) (he : ∀ᶠ b in 𝓝 a, invariant (σ b) = scale 4 b)
    (g : G K) :
    ∀ᶠ B in 𝓝 (g • pack.symm (σ a)), ∀ b : Y K, invariant (pack B) = scale 4 b →
      ∃ h : G K, h • pack.symm (σ b) = B := by
  obtain ⟨u,rfl⟩ := project_surjective g
  suffices H : ∀ᶠ x in 𝓝 (pack (project u • pack.symm (σ a))), ∀ b : Y K,
      invariant x = scale 4 b → ∃ h : G K, h • pack.symm (σ b) = pack.symm x by
    filter_upwards [pack_continuous.continuousAt.tendsto.eventually H] with B h
    rwa [LinearEquiv.symm_apply_apply] at h
  rw [← translated_open u ha hr he,eventually_map]
  have ht : Tendsto y (𝓝 (center a)) (𝓝 a) := (analytic_y (K:=K) (center a)).continuousAt.tendsto
  filter_upwards [valid_near (valid_center a),ht.eventually he] with v hv h
  rw [translated_action _ _ hv,LinearEquiv.symm_apply_apply,Glue.Packet.label_point,
    LinearEquiv.apply_symm_apply,h]
  intro b hb
  rw [← Glue.Packet.scale_injective (by norm_num : (4 : K) ≠ 0) hb]
  exact ⟨_,rfl⟩

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.orbit_near
