import JacobianPatch
import RealCountGrid
import RealUnfoldCells

/-! # The real branches on the actual height window

Retain all local classes over a label, and separate different labels by
their invariant tuples. The half-mass comes from the ratio in a single
patch, independently of how often a class needs a new analytic section.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace TwoMarked.RealUnfold
open Orbit Jacobian Comparison.Tensor SectionAtlas RealCount

variable {D : SectionAtlas.Family ℝ} (h : D.Real)

def realized (h : D.Real) (u : D.Piece) : Branch unitTensors where
  A := unitLabels ∩ D.region u.1
  σ := (D.patch u.1).rep u.2
  e := (D.patch u.1).e
  pos := h.epos _
  meas := closed_unitLabels.measurableSet.inter (h.measurable _)
  cont := by
    have hc : Continuous (pack (K := ℝ)).symm :=
      continuous_matrix fun i j => by simp only [unpack_apply]; fun_prop
    exact fun a ha =>
      (hc.continuousAt.comp ((h.sound _ _ ha.2).analytic u.2).continuousAt).continuousWithinAt
  maps := by
    intro a ha x
    rw [act_eq,unitTensors_smul]
    have hp := h.sound _ _ ha.2
    exact ⟨(hp.read u.2).symm ▸ ha.1,hp.disc_ne u.2 0,hp.soluble u.2⟩

theorem realized_separate (u : D.Piece) : (realized h u).Separate := by
  intro a ha b hb g he
  exact ((h.sound _ _ ha.2).read_smul u.2 g).symm.trans
    ((congrArg readLabel he).trans ((h.sound _ _ hb.2).read u.2))

theorem realized_stabilizers (u : D.Piece) : (realized h u).Stabilizers :=
  fun _ ha => (h.sound _ _ ha.2).stab u.2

theorem realized_analytic (u : D.Piece) : (realized h u).Analytic := by
  intro a ha
  have hp := h.sound _ _ ha.2
  have e : pack ∘ (realized h u).σ = (D.patch u.1).σ u.2 := by
    ext b
    simp [realized,Patch.rep]
  refine ⟨by rw [e]; exact hp.analytic u.2,hp.regular u.2,?_⟩
  filter_upwards [hp.he u.2] with b hb
  rw [← Function.comp_apply (f := pack),e,hb]

theorem realized_active {a : Labels} (ha : a ∈ unitLabels)
    {j : ℕ} (hj : a ∈ D.region j) :
    Nat.card (Active (realized h) a) = (D.patch j).n := by
  let f : Fin (D.patch j).n → Active (realized h) a := fun i => ⟨⟨j,i⟩,ha,hj⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i k he
      have e : (⟨j,i⟩ : D.Piece) = ⟨j,k⟩ := congrArg Subtype.val he
      exact eq_of_heq (Sigma.mk.inj e).2
    · rintro ⟨⟨k,i⟩,_,hk⟩
      have he : k = j := by
        by_contra hn
        exact disjoint_left.mp (h.disj hn) hk hj
      subst k
      exact ⟨i,rfl⟩
  rw [← Nat.card_eq_of_bijective f hb,Nat.card_fin]

theorem realized_half {a : Labels} (ha : a ∈ unitLabels) (hg : Good a) :
    ∑' u, (realized h u).contribution a = (2 : ℝ≥0∞)⁻¹ := by
  have hm : a ∈ ⋃ j, D.region j := by rw [h.union]; exact hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  refine half _ ?_ (h.epos j) ?_
  · rintro ⟨k,i⟩ ⟨_,hk⟩
    have he : k = j := by
      by_contra hn
      exact disjoint_left.mp (h.disj hn) hk hj
    subst k
    rfl
  · rw [realized_active h ha hj,h.order]

theorem realized_image {B : Tensor} (hb : B ∈ unitTensors) (u : D.Piece) :
    B ∈ (realized h u).image ↔ D.selected u B := by
  constructor
  · rintro ⟨a,ha,g,rfl⟩
    rw [SectionAtlas.Family.selected]
    have he : readLabel (g • (realized h u).σ a) = a :=
      (h.sound _ _ ha.2).read_smul u.2 g
    rw [he]
    exact ⟨ha.2,g,rfl⟩
  · rintro ⟨ha,g,hg⟩
    exact ⟨readLabel B,⟨hb.1,ha⟩,g,hg⟩

theorem real_sections (h : D.Real) :
    ∃ (ι : Type) (_ : Countable ι) (f : ι → Branch unitTensors),
      (∀ i, (f i).Separate) ∧ (∀ i, (f i).Stabilizers) ∧ (∀ i, (f i).Analytic) ∧
      (∀ i, (f i).A ⊆ unitLabels) ∧
      (∀ a ∈ unitLabels, Good a → ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ B ∈ unitTensors, Good (readLabel B) → ∃! i, B ∈ (f i).image) := by
  refine ⟨D.Piece,inferInstance,realized h,realized_separate h,realized_stabilizers h,
    realized_analytic h,fun _ => inter_subset_left,fun _ => realized_half h,?_⟩
  intro B hb hg
  simp_rw [realized_image h hb]
  exact h.toPartitions.unique hg hb.2.2

end TwoMarked.RealUnfold
#print axioms TwoMarked.RealUnfold.real_sections
