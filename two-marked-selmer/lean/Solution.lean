import Statement
import SelmerEmbedding
import KummerMean

/-! # A proof of the stand-alone Mathlib statement in Statement.lean -/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace MarkedMean

theorem curve_eq (A : Label) : curve A = TwoMarked.model A := by
  obtain ⟨a,b,r,s⟩ := A
  rfl

theorem interval_iff {u : ℝ} {n : ℤ} : n ∈ interval u ↔ |(n : ℝ)| ≤ u := by
  rw [interval,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

theorem box_eq {H : ℝ} (hH : 0 ≤ H) :
    box H = TwoMarked.Corollary.labels Set.univ H := by
  ext ⟨a,b,r,s⟩
  rw [TwoMarked.manuscript_box hH]
  have hh : |(r:ℝ) + s| = |-(r:ℝ) - s| := by rw [sub_eq_add_neg,← neg_add,abs_neg]
  simp only [box,mem_filter,mem_product,interval_iff,curve_eq,Set.mem_univ,true_and,
    and_assoc,hh]

theorem admissible_iff {A : Label} {z : Cochain A} :
    admissible z ↔ z ∈ TwoMarked.Selmer.everywhere A :=
  TwoMarked.Selmer.everywhere_iff_all_embeddings.symm

def liftRep {A : Label} (f : {z : Cochain A // admissible z}) :
    TwoMarked.Selmer.everywhere A :=
  ⟨f.val,admissible_iff.mp f.property⟩

def liftClass (A : Label) : Sel₂ A → TwoMarked.Selmer.Sel₂ A :=
  Quotient.lift (fun f => QuotientAddGroup.mk (liftRep f))
    (fun f g h => (TwoMarked.Selmer.same_class_iff A (liftRep f) (liftRep g)).mpr h)

def compare (A : Label) : Sel₂ A ≃ TwoMarked.Selmer.Sel₂ A :=
  Equiv.ofBijective (liftClass A) (by
    constructor
    · intro s t
      refine Quotient.inductionOn₂ s t ?_
      intro f g h
      exact Quotient.sound ((TwoMarked.Selmer.same_class_iff A (liftRep f) (liftRep g)).mp h)
    · intro w
      obtain ⟨f,rfl⟩ := (QuotientAddGroup.mk'_surjective _) w
      exact ⟨Quotient.mk (classes A) ⟨f.val,admissible_iff.mpr f.property⟩,rfl⟩)

theorem mean_eq (R : Set Label) (H : ℝ) :
    mean (TwoMarked.Corollary.labels R H) = TwoMarked.meanOn R H := by
  unfold mean TwoMarked.meanOn
  congr 1
  exact sum_congr rfl fun A _ => congrArg Nat.cast (Nat.card_congr (compare A))

theorem solution : Conclusion := by
  refine ⟨?_,?_,?_⟩
  · intro A h
    rw [curve_eq] at h
    let := TwoMarked.exact_average.1 A h
    exact Finite.of_equiv _ (compare A).symm
  · refine TwoMarked.mean_twelve.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with H hH
    rw [box_eq hH,mean_eq]
  · intro m hm U hU
    refine (TwoMarked.mean_residue U hU).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with H hH
    rw [box_eq hH]
    have he : ((TwoMarked.Corollary.labels Set.univ H).filter fun A => residue m A ∈ U) =
        TwoMarked.Corollary.labels (TwoMarked.Exhaust.cut U) H :=
      (TwoMarked.Exhaust.filter_cut U _).symm
    rw [he,mean_eq]

end MarkedMean

#print axioms MarkedMean.solution
