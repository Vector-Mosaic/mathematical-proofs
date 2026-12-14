import FTNormal
import FTGroup

/-!
# The first derivative of a translated elliptic curve map

One local addition law serves the three paths in which the left, right,
or both entries vary. Linearity of its derivative at the origin gives
additivity. A translation back to the original chart detects vanishing.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Elliptic.Specialize Filter
open scoped Classical WeierstrassCurve Topology

variable {W : WeierstrassCurve ℂ} {z : ℂ} {f g : ℂ → W.toAffine.Point}

/-- Use the same continuous linear map for all paths through a fixed
pair of representatives, normalizing the output in chart k. -/
private theorem linear_add {P Q : W.toAffine.Point} {r t : Triple} {k : Fin 3}
    (hr : Represents P r) (ht : Represents Q t) (hk : raw (P + Q) k ≠ 0) :
    ∃ D : Triple × Triple →L[ℂ] Triple, ∀ (f g : ℂ → W.toAffine.Point)
      {a b : ℂ → Triple} {a' b' : Triple} {z : ℂ},
      a z = r → b z = t → HasDerivAt a a' z → HasDerivAt b b' z →
      (∀ᶠ y in 𝓝 z, Represents (f y) (a y)) →
      (∀ᶠ y in 𝓝 z, Represents (g y) (b y)) →
      HasDerivAt (fun y => normPoint k (f y + g y)) (D (a', b')) z := by
  obtain ⟨F, hF, hrep⟩ := analytic_add_at P Q r t hr ht
  have hne : F (r, t) k ≠ 0 := (raw_ne (hrep.self_of_nhds P Q hr ht)).mp hk
  have hD := ((analytic_normal hne).comp hF).differentiableAt.hasFDerivAt
  refine ⟨fderiv ℂ (normal k ∘ F) (r, t), fun f g a b a' b' z ha hb hda hdb hra hrb => ?_⟩
  have he : (r, t) = (a z, b z) := by rw [ha, hb]
  have hp := hda.prodMk hdb
  apply (hD.comp_hasDerivAt_of_eq z hp he).congr_of_eventuallyEq
  rw [he] at hrep
  filter_upwards [hp.continuousAt.eventually hrep, hra, hrb] with y hy hfy hgy
  exact (normal_eq (hy _ _ hfy hgy) k).symm

private theorem centered (hf : HolAt f z) :
    HasDerivAt (fun y => normPoint 1 (f y - f z)) (fun i => dlog i f z) z ∧
      ∀ᶠ y in 𝓝 z, Represents (f y - f z) (normPoint 1 (f y - f z)) := by
  have hne : raw (f z - f z) 1 ≠ 0 := by simp [raw]
  obtain ⟨ha, he⟩ := (hf.sub (HolAt.const (f z) z)).normalized hne
  refine ⟨hasDerivAt_pi.mpr fun i => ?_, he.mono fun _ hy => norm_rep _ hy⟩
  exact (hasDerivAt_pi.mp ha.differentiableAt.hasDerivAt i).differentiableAt.hasDerivAt

theorem dlog_add (i : Fin 3) (hf : HolAt f z) (hg : HolAt g z) :
    dlog i (fun y => f y + g y) z = dlog i f z + dlog i g z := by
  have h₀ := norm_rep (0 : W.toAffine.Point) (k := 1) (by simp [raw])
  obtain ⟨D, hD⟩ := linear_add h₀ h₀ (k := 1) (by simp [raw])
  obtain ⟨df, hrf⟩ := centered hf
  obtain ⟨dg, hrg⟩ := centered hg
  have dc := hasDerivAt_const z (normPoint 1 (0 : W.toAffine.Point))
  have hr₀ : ∀ᶠ _y in 𝓝 z, Represents (0 : W.toAffine.Point) (normPoint 1 (0 : W.toAffine.Point)) :=
    Eventually.of_forall (fun _ => h₀)
  have hsum := hD (fun y => f y - f z) (fun y => g y - g z)
    (by rw [sub_self]) (by rw [sub_self]) df dg hrf hrg
  have hleft := hD (fun y => f y - f z) (fun _ => 0)
    (by rw [sub_self]) rfl df dc hrf hr₀
  have hright := hD (fun _ => 0) (fun y => g y - g z)
    rfl (by rw [sub_self]) dc dg hr₀ hrg
  simp only [sub_add_sub_comm] at hsum
  simp only [add_zero] at hleft
  simp only [zero_add] at hright
  unfold dlog
  rw [(hasDerivAt_pi.mp hsum i).deriv, (hasDerivAt_pi.mp hleft i).deriv,
    (hasDerivAt_pi.mp hright i).deriv]
  change _ = (D (_, 0) + D (0, _)) i
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem dlog_zero_normal (hf : HolAt f z) (hd : ∀ i, dlog i f z = 0)
    {k : Fin 3} (hk : raw (f z) k ≠ 0) (i : Fin 3) :
    deriv (fun y => normPoint k (f y) i) z = 0 := by
  have h₀ := norm_rep (0 : W.toAffine.Point) (k := 1) (by simp [raw])
  obtain ⟨D, hD⟩ := linear_add h₀ (raw_rep (f z)) (k := k) (by rwa [zero_add])
  obtain ⟨df, hrf⟩ := centered hf
  have he : (fun j => dlog j f z) = (0 : Triple) := funext hd
  rw [he] at df
  have hf' := hD (fun y => f y - f z) (fun _ => f z) (by rw [sub_self]) rfl
    df (hasDerivAt_const z (raw (f z))) hrf (Eventually.of_forall fun _ => raw_rep (f z))
  rw [show ((0 : Triple), (0 : Triple)) = 0 from rfl, map_zero] at hf'
  simp only [sub_add_cancel] at hf'
  exact (hasDerivAt_pi.mp hf' i).deriv

#print axioms dlog_add
#print axioms dlog_zero_normal

end PrimeTwists.ModularMap
