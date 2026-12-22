import SectionAtlas
import GlueRegular
import ComparisonLabelCell
import MaskAction
import QuarticTensorDiscRegular

/-! # Branches supplied by a partition into analytic patches

The undilated label identifies the patch. Its choice of soluble orbit
identifies the section. This uniqueness applies simultaneously at infinity
and at every finite place.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace TwoMarked.SectionAtlas
open Orbit Jacobian Comparison.Tensor LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

theorem scale_read (B : Mat K) :
    scale 4 (readLabel B) = invariant (pack B) := by
  rw [invariant_pack,readLabel,scale_labels]
  apply congrArg labels
  obtain ⟨a,b,r,s⟩ := label B
  simp only [dilate,Prod.mk.injEq]
  constructor
  · field_simp
  constructor
  · field_simp
  constructor <;> field_simp

theorem read_iff {B : Mat K} {a : Y K} :
    readLabel B = a ↔ invariant (pack B) = scale 4 a := by
  rw [← scale_read]
  exact (Glue.Packet.scale_injective (F := K) (by norm_num : (4 : K) ≠ 0)).eq_iff.symm

variable {P : Patch K} {a : Y K}

theorem Patch.At.read (h : P.At a) (i : Fin P.n) :
    readLabel (P.rep i a) = a := by
  rw [read_iff,Patch.rep,LinearEquiv.apply_symm_apply]
  exact (h.he i).self_of_nhds

theorem Patch.At.read_smul (h : P.At a) (i : Fin P.n) (g : G K) :
    readLabel (g • P.rep i a) = a := by
  rw [read_iff,Glue.Packet.label_point,← read_iff]
  exact h.read i

theorem Patch.At.disc_ne (h : P.At a) (i : Fin P.n) (k : Fin 4) :
    QuarticGap.disc (QuarticGap.quarticOf (P.rep i a) k) ≠ 0 := by
  have he := read_iff.mp (h.read i)
  rw [invariant_pack] at he
  have eq : label (P.rep i a) = params a :=
    Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1)
      (Prod.ext (congrFun he 2) (congrFun he 3)))
  rw [QuarticGap.disc_quarticOf_regular eq h.good.1 h.good.2]
  exact mul_ne_zero (by norm_num) h.good.1

namespace Family
variable (D : Family K)

abbrev Piece := Σ j, Fin (D.patch j).n

def selected (u : D.Piece) (B : Mat K) : Prop :=
  readLabel B ∈ D.region u.1 ∧
    ∃ g : G K, g • (D.patch u.1).rep u.2 (readLabel B) = B

variable {D} {A : Set (Y K)}

theorem Partitions.unique (h : D.Partitions A) {B : Mat K}
    (ha : readLabel B ∈ A) (hb : Soluble B) : ∃! u, D.selected u B := by
  rw [← h.union] at ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp ha
  obtain ⟨i,hi,hu⟩ := (h.sound _ _ hj).cover B (scale_read B).symm hb
  refine ⟨⟨j,i⟩,⟨hj,hi⟩,?_⟩
  rintro ⟨k,l⟩ ⟨hk,hl⟩
  have hjk : k = j := by
    by_contra hn
    exact disjoint_left.mp (h.disj hn) hk hj
  subst k
  exact congrArg (Sigma.mk j) (hu l hl)

end Family
end TwoMarked.SectionAtlas
