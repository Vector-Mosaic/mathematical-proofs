import SectionAtlasClass
import SectionAtlasRoot

/-! # Reading the common stabilizer order from one label -/
noncomputable section
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {P : Patch K} {a : Y K}

theorem Patch.At.order (h : P.At a) (hn : 0 < P.n) :
    P.e = LocalMass.order (modelAt a) :=
  (h.stab ⟨0,hn⟩).symm.trans (stab_card h.good (label_iff.mpr (h.label ⟨0,hn⟩)))

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.Patch.At.order
