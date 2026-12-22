import SectionAtlasOpen

/-! # Countable disjoint label regions subordinate to the analytic charts -/
noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit

variable {X : Type} [TopologicalSpace X] {s : Set X}

theorem disjoint_cover [SecondCountableTopology X]
    (hs : s.Nonempty) (U : s → Set X)
    (ho : ∀ a, IsOpen (U a)) (hm : ∀ a, a.val ∈ U a) (hsub : ∀ a, U a ⊆ s) :
    ∃ f : ℕ → s, (⋃ j, disjointed (U ∘ f) j) = s := by
  have he : (⋃ a, U a) = s :=
    Set.Subset.antisymm (Set.iUnion_subset hsub) (fun a ha => Set.mem_iUnion.mpr ⟨⟨a,ha⟩, hm ⟨a,ha⟩⟩)
  obtain ⟨T,hT,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  rw [he,Set.biUnion_eq_iUnion] at hU
  have ht : T.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    rw [← hU] at ha
    obtain ⟨t,_⟩ := Set.mem_iUnion.mp ha
    exact ⟨t.val,t.property⟩
  obtain ⟨d,hd⟩ := Set.Countable.exists_surjective ht hT
  refine ⟨fun j => (d j).val,?_⟩
  rw [iUnion_disjointed]
  exact (hd.iUnion_comp (fun t => U t.val)).trans hU

theorem disjoint_clopen {U : ℕ → Set X} (h : ∀ i, IsClopen (U i)) (j : ℕ) :
    IsClopen (disjointed U j) := by
  rw [disjointed_eq_inter_compl]
  apply (h j).inter
  simpa only [Finset.mem_range] using (isClopen_biInter_finset (s:=Finset.range j)
    (f:=fun k => (U k)ᶜ) (fun k _ => (h k).compl))

def witness (K : Type) [NontriviallyNormedField K] : Y K :=
  labels ((0:K),0,0,1)

theorem witness_good (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] :
    Good (witness K) := by
  simp only [Good,witness,modelAt,scale_labels]
  norm_num [dilate,labels,weier,WeierstrassCurve.Δ,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

end TwoMarked.SectionAtlas
