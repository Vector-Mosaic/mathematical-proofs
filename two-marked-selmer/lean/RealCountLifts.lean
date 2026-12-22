import RealCountTransport
import GlueGroup

/-! # Integral lifts acting on the real tensor space -/
open Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace TwoMarked.RealCount

open QuarticGap Orbit

scoped instance liftAction : MulAction (G' ℤ) (Mat ℝ) :=
  MulAction.compHom _ (G'.map (algebraMap ℤ ℝ))

theorem lift_smul (g : G' ℤ) (B : Mat ℝ) : g • B = transform (realLift g.val) B := rfl

theorem lift_det (g : G' ℤ) (i : Fin 4) : ‖(realLift g.val i).det‖ = 1 := by
  change ‖((algebraMap ℤ ℝ).mapMatrix (g.val i)).det‖ = 1
  rw [← RingHom.map_det]
  rcases Int.isUnit_iff.mp (g.isUnit_det i) with h|h <;> simp [h]

theorem regular_transporters {A : Set (Mat ℝ)} {x : Mat ℝ}
    (hreg : ∀ i, disc (quarticOf x i) ≠ 0) (L : ℝ) (hbox : ∀ y ∈ A, ‖y‖ ≤ L) :
    transportFinite (G' ℤ) A x :=
  transportFinite_of_regular A x id continuousAt_id G'.val
    (fun _ _ h => G'.ext h) lift_smul
    (fun g => (G'.map (algebraMap ℤ ℝ) g).property) lift_det hreg L hbox

theorem regular_hits_finite {A : Set (Mat ℝ)} {x : Mat ℝ}
    (hreg : ∀ i, disc (quarticOf x i) ≠ 0) (L : ℝ) (hbox : ∀ y ∈ A, ‖y‖ ≤ L) :
    (hits (G' ℤ) A x).Finite := by
  obtain ⟨T,hT⟩ := regular_transporters hreg L hbox
  exact T.finite_toSet.subset hT.self_of_nhds

theorem regular_stabilizer_finite {x : Mat ℝ}
    (hreg : ∀ i, disc (quarticOf x i) ≠ 0) :
    (MulAction.stabilizer (G' ℤ) x : Set (G' ℤ)).Finite :=
  (regular_hits_finite (A := {x}) hreg ‖x‖ (by simp)).subset
    (fun _ hg => Set.mem_singleton_iff.mpr (MulAction.mem_stabilizer_iff.mp hg))

end TwoMarked.RealCount
