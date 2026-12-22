import SectionAtlasBox
import SectionAtlasPartition
import SectionAtlasOrder

/-!
# Analytic charts with fixed integralizing cosets

Every p-adic branch starts at an integral tensor. Shrinking the label ball
can fix all the sets of integralizing cosets and all root tests at once.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

variable {p : ℕ} [Fact p.Prime] {a : Y ℚ_[p]}

def Patch.Fixed (P : Patch ℚ_[p]) (a b : Y ℚ_[p]) : Prop :=
  ∀ i, integral (P.rep i b) ∧ Glue.choices (P.rep i b) = Glue.choices (P.rep i a) ∧
    (LocalLift.HasRoot (P.rep i b) ↔ LocalLift.HasRoot (P.rep i a))

theorem fixed_near {P : Patch ℚ_[p]} (h : P.At a) (hi : ∀ i, integral (P.rep i a)) :
    ∀ᶠ b in 𝓝 a, P.Fixed a b := by
  unfold Patch.Fixed
  apply eventually_all.mpr
  intro i
  have hd := regular_quartic h.good (label_iff.mpr (h.label i))
  have ht : Tendsto (P.rep i) (𝓝 a) (𝓝 (P.rep i a)) :=
    unpack_continuous.continuousAt.tendsto.comp (h.analytic i).continuousAt.tendsto
  exact ht.eventually <| ((QuarticGap.clopen_integral p).isOpen.eventually_mem (hi i)).and
    ((QuarticGap.choices_locally_constant (hi i) hd).and (hasRoot_eventually hd))

theorem padic_data (hg : Good a) :
    Finite (Classes a) ∧ Nat.card (Classes a) =
      (if p=2 then 2 else 1) * LocalMass.order (modelAt a) := by
  rw [mul_comm]
  exact padic_count hg.1 hg.2

theorem padic_near (hg : Good a) (hi : ∀ i, ‖a i‖ ≤ 1) :
    ∃ (P : Patch ℚ_[p]) (U : Set (Y ℚ_[p])), 0 < P.n ∧ 0 < P.e ∧ P.n = (if p=2 then 2 else 1)*P.e ∧
      IsClopen U ∧ a ∈ U ∧ ∀ b ∈ U, P.At b ∧ (∀ i, ‖b i‖ ≤ 1) ∧ P.Fixed a b := by
  have hb : ∀ᶠ b in 𝓝 a, BoundedBy (box 1) b := by
    filter_upwards [good_near hg,integral_near hi] with b hgb hib
    exact padic_bound hgb hib
  obtain ⟨_,he⟩ := padic_data hg
  have hc : ∀ᶠ b in 𝓝 a, Finite (Classes b) ∧ Nat.card (Classes b) = Nat.card (Classes a) := by
    filter_upwards [good_near hg,order_near hg] with b hgb ho
    obtain ⟨hf',he'⟩ := padic_data hgb
    exact ⟨hf',by rw [he',ho,he]⟩
  obtain ⟨P,hn,hP,hI,h⟩ := patch_near (smooth_padic p) hg (box_compact zero_le_one) hb hc
  have H := h.and ((integral_near hi).and (fixed_near h.self_of_nhds hI))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp H
  have hp := order_pos hg
  refine ⟨P,Metric.ball a r,?_,hP.symm ▸ hp,by rw [hn,hP,he],
    IsUltrametricDist.isClopen_ball _ _,Metric.mem_ball_self hr,fun _ hb => hu hb⟩
  rw [hn,he]
  exact Nat.mul_pos (by split <;> decide) hp

theorem padic (p : ℕ) [Fact p.Prime] : ∃ D : Family ℚ_[p], D.Padic := by
  let s : Set (Y ℚ_[p]) := {a | Good a ∧ ∀ i, ‖a i‖ ≤ 1}
  have hs : s.Nonempty := by
    refine ⟨witness ℚ_[p],witness_good ℚ_[p],fun i => ?_⟩
    fin_cases i <;> simp [witness,labels]
  choose P U hn he hord ho hm hU using fun a : s => padic_near a.property.1 a.property.2
  obtain ⟨f,hf⟩ := disjoint_cover hs U (fun a => (ho a).isOpen) hm
    (fun a b hb => ⟨(hU a b hb).1.good,(hU a b hb).2.1⟩)
  let D : Family ℚ_[p] := ⟨disjointed (U ∘ f), P ∘ f⟩
  have h (j) (a) (ha : a ∈ D.region j) := hU (f j) a (disjointed_subset (U ∘ f) j ha)
  refine ⟨D,⟨⟨fun j a ha => (h j a ha).1,hf,disjoint_disjointed _,
    fun j => hn (f j),fun j => he (f j)⟩,
    disjoint_clopen (U:=U ∘ f) (fun j => ho (f j)),fun j => hord (f j),
    fun j i a ha => ((h j a ha).2.2 i).1,?_,?_⟩⟩
  · intro j i a ha b hb
    exact ((h j a ha).2.2 i).2.1.trans ((h j b hb).2.2 i).2.1.symm
  · intro j i a ha b hb
    exact ((h j a ha).2.2 i).2.2.trans ((h j b hb).2.2 i).2.2.symm

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.padic
