import Mask
import RealCountReduction
import DescentFree
import DescentUpper
import DescentCover
import Upper

/-! # Concrete finite masks for counting

The lower count uses a single witnessed residue class. For the upper
bound the labels with rational two-torsion or coincident marks are already
handled separately. Every retained tensor has trivial rational stabilizer,
even before imposing all of the finite-place conditions.
-/
noncomputable section
open TwoMarked.Orbit TwoMarked.Glue TwoMarked.Comparison
open scoped Classical
namespace TwoMarked.Mask

def Eligible (x : Label) : Prop :=
  (model x).Δ ≠ 0 ∧ ¬UpperBound.Repeated x ∧ ¬UpperBound.Reducible x

def points {X : Type} (x : Label) (s : Set X) : Finset X :=
  if h : Eligible x ∧ s.Finite then h.2.toFinset else ∅

def W (q P : ℕ) (x : Label) : Window IntegralOrbit RationalOrbit :=
  window (points x (raw q P x)) (points x (genuine q x)) exceptional

def windows (q : ℕ) (P : ℕ → ℕ) (k _N : ℕ) (x : Label) := W q (P k) x

abbrev Item := Σ _ : Label, IntegralOrbit

def group (q P : ℕ) (F : Finset Label) : Finset Item :=
  F.sigma (fun x => (W q P x).raw)

variable {q P : ℕ} {x : Label} {o : IntegralOrbit} {c : RationalOrbit}

theorem mem_group {F : Finset Label} {a : Item} :
    a ∈ group q P F ↔ a.1 ∈ F ∧ a.2 ∈ (W q P a.1).raw := Finset.mem_sigma

theorem of_mem_points {X : Type} {s : Set X} {o : X} (h : o ∈ points x s) :
    Eligible x ∧ o ∈ s := by
  unfold points at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2.mem_toFinset.mp h⟩
  · simp at h

theorem member (h : o ∈ (W q P x).raw) : Eligible x ∧ o ∈ raw q P x :=
  of_mem_points h

theorem class_member (h : c ∈ (W q P x).classes) : Eligible x ∧ c ∈ genuine q x :=
  of_mem_points h

theorem passes (h : o ∈ (W q P x).raw) {A : Mat ℤ} (he : integralOrbit A = o) :
    Passes q P x (rationalize A) :=
  (raw_iff (B := rationalize A) (congrArg forget he)).mp (member h).2

theorem unique_label {y : Label} {q' P' : ℕ} (hx : o ∈ (W q P x).raw)
    (hy : o ∈ (W q' P' y).raw) : x = y := by
  have h := (passes hx (integralOrbit_out o)).label.symm.trans
    (passes hy (integralOrbit_out o)).label
  simpa [Projection.scaled,dilate,Prod.ext_iff] using h

end TwoMarked.Mask
