import SectionAtlasOpen
import DescentLocalRoot

/-! # Every chart family has exactly one strict branch -/
noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {P : Patch K} {a : Y K}

theorem Patch.At.label (h : P.At a) (i : Fin P.n) :
    Orbit.label (P.rep i a) = params a := by
  apply label_iff.mp
  rw [Patch.rep,LinearEquiv.apply_symm_apply]
  exact (h.he i).self_of_nhds

theorem Patch.At.unique_root [CharZero K] (h : P.At a) :
    ∃! i, LocalLift.HasRoot (P.rep i a) := by
  let b := scale 4 a
  let B := B0 (b 0) (b 1) (b 2) (b 3)
  have hb : Orbit.label B = params a := label_B0 _ _ _ _
  have hs : Soluble B := ((hasRoot_iff h.good.1 h.good.2 hb).mpr ⟨1,one_smul _ _⟩).soluble
  simp_rw [fun i => hasRoot_iff h.good.1 h.good.2 (h.label i)]
  exact
    h.cover B (label_iff.mpr hb) hs

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.Patch.At.unique_root
