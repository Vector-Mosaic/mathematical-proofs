import SectionAtlasBox
import SectionAtlasPartition
import SectionAtlasOrder

/-! # Countably many real analytic charts for every soluble class -/
noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

theorem real_data {a : Y ℝ} (hg : Good a) :
    Finite (Classes a) ∧ 2 * Nat.card (Classes a) = LocalMass.order (modelAt a) :=
  real_count hg.1 hg.2

theorem real_near {a : Y ℝ} (hg : Good a) :
    ∃ (P : Patch ℝ) (U : Set (Y ℝ)), 0 < P.n ∧ 0 < P.e ∧ P.e = 2*P.n ∧
      IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U, P.At b := by
  obtain ⟨r,hr,hb⟩ := real_bound_near hg
  obtain ⟨_,he⟩ := real_data hg
  have hc : ∀ᶠ b in 𝓝 a, Finite (Classes b) ∧ Nat.card (Classes b) = Nat.card (Classes a) := by
    filter_upwards [good_near hg,order_near hg] with b hgb ho
    obtain ⟨hf',he'⟩ := real_data hgb
    exact ⟨hf',by omega⟩
  obtain ⟨P,hn,hP,_,h⟩ := patch_near smooth_real hg (box_compact hr) hb hc
  obtain ⟨U,hu,ho,ha⟩ := mem_nhds_iff.mp h
  have hp := order_pos hg
  exact ⟨P,U,by omega,by omega,by omega,ho,ha,fun _ hb => hu hb⟩

theorem real : ∃ D : Family ℝ, D.Real := by
  let s : Set (Y ℝ) := {a | Good a}
  have hs : s.Nonempty := ⟨witness ℝ,witness_good ℝ⟩
  choose P U hn he hord ho hm hU using fun a : s => real_near a.property
  obtain ⟨f,hf⟩ := disjoint_cover hs U ho hm (fun a b hb => (hU a b hb).good)
  let D : Family ℝ := ⟨disjointed (U ∘ f), P ∘ f⟩
  refine ⟨D,⟨⟨?_,hf,disjoint_disjointed _,fun j => hn (f j),fun j => he (f j)⟩,
    ?_,fun j => hord (f j)⟩⟩
  · exact fun j a ha => hU (f j) a (disjointed_subset (U ∘ f) j ha)
  · exact MeasurableSet.disjointed (f:=U ∘ f) fun j => (ho (f j)).measurableSet

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.real
