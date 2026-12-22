import SectionAtlasOpen
import DescentLocalOrbit
import QuarticTensorDiscRegular

/-!
# Persistence of an atlas over a compact set of representatives

The orbit relation itself need not be tested for closedness. The compact
soluble representatives outside the interior of the saturation have a
closed set of labels. This set misses the label where the atlas was chosen.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

def BoundedBy (s : Set (Mat K)) (a : Y K) : Prop :=
  ∀ B : Mat K, invariant (pack B) = scale 4 a → Soluble B → ∃ g : G K, g • B ∈ s

def Patch.Reaches (P : Patch K) (a : Y K) : Prop :=
  ∀ B : Mat K, invariant (pack B) = scale 4 a → Soluble B →
    ∃ i, ∃ g : G K, g • P.rep i a = B

def Patch.saturation (P : Patch K) : Set (Mat K) :=
  {B | ∀ b : Y K, invariant (pack B) = scale 4 b →
    ∃ i, ∃ g : G K, g • P.rep i b = B}

omit [CompleteSpace K] in
theorem soluble_smul {B : Mat K} (h : Soluble B) (g : G K) : Soluble (g • B) := by
  obtain ⟨u,rfl⟩ := project_surjective g
  exact h.transform (u.property.trans_ne one_ne_zero)

omit [CompleteSpace K] in
theorem invariant_continuous : Continuous (invariant ∘ (pack (K:=K))) := by
  apply Continuous.comp _ pack_continuous
  exact continuous_iff_continuousAt.mpr fun x => (analytic_invariant x).continuousAt

variable [CharZero K] {P : Patch K} {a : Y K}

theorem regular_quartic {B : Mat K} (hg : Good a)
    (hl : invariant (pack B) = scale 4 a) :
    QuarticGap.disc (QuarticGap.firstQuartic B) ≠ 0 := by
  have h := QuarticGap.disc_quarticOf_regular (label_iff.mp hl) hg.1 hg.2 0
  exact h.trans_ne (mul_ne_zero (by norm_num) hg.1)

theorem reached_interior (ha : ∀ i, AnalyticAt K (P.σ i) a)
    (hr : ∀ i, Regular (P.rep i a)) (he : ∀ i, ∀ᶠ b in 𝓝 a, invariant (P.σ i b) = scale 4 b)
    (h : P.Reaches a) {B : Mat K} (hs : Soluble B)
    (hl : invariant (pack B) = scale 4 a) : B ∈ interior P.saturation := by
  obtain ⟨i,g,rfl⟩ := h B hl hs
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [orbit_near (ha i) (hr i) (he i) g] with C hc b hb
  exact ⟨i,hc b hb⟩

variable [ProperSpace K] [IsAbsoluteValue (norm : K → ℝ)]
theorem reaches_near {s : Set (Mat K)} (hs : IsCompact s)
    (hb : ∀ᶠ b in 𝓝 a, BoundedBy s b)
    (ha : ∀ i, AnalyticAt K (P.σ i) a) (hr : ∀ i, Regular (P.rep i a))
    (he : ∀ i, ∀ᶠ b in 𝓝 a, invariant (P.σ i b) = scale 4 b)
    (h : P.Reaches a) : ∀ᶠ b in 𝓝 a, P.Reaches b := by
  let bad := (s ∩ {B : Mat K | Soluble B}) \ interior P.saturation
  have hc : IsCompact bad := (hs.inter_right Cover.soluble_closed).diff isOpen_interior
  have hn : scale 4 a ∉ (invariant ∘ pack) '' bad := by
    rintro ⟨B,⟨⟨_,hs'⟩,hn⟩,hl⟩
    exact hn (reached_interior ha hr he h hs' hl)
  have ho := (hc.image invariant_continuous).isClosed.isOpen_compl
  filter_upwards [hb,(scale (4:K)).continuous.continuousAt.tendsto.eventually
      (ho.eventually_mem hn)] with b hB hm
  intro B hl hs'
  obtain ⟨g,hg⟩ := hB B hl hs'
  have hl' := (Glue.Packet.label_point g B).trans hl
  have hi : g • B ∈ interior P.saturation := by
    by_contra hneg
    exact hm ⟨g • B,⟨⟨hg,soluble_smul hs' g⟩,hneg⟩,hl'⟩
  obtain ⟨i,k,hk⟩ := (show g • B ∈ P.saturation from interior_subset hi) b hl'
  exact ⟨i,g⁻¹*k,by rw [mul_smul,hk,inv_smul_smul]⟩

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.reaches_near
