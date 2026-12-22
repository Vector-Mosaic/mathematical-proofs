import MaskSound
import LocalLiftRealHeight
import SieveRemainder

/-! # The common height scale and the actual group of representatives -/
noncomputable section
open TwoMarked.Orbit TwoMarked.Glue TwoMarked.Comparison
open Filter Topology
open scoped Classical
namespace TwoMarked.Mask

abbrev constant : ℝ := 1296*128

theorem one_constant : 1 ≤ constant := by norm_num [constant]

variable {q P N : ℕ} {x : Label} {o : IntegralOrbit} {F : Finset Label}

theorem one_scale (N : ℕ) : 1 ≤ orbitScale 128 N :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _)

theorem uniform {R : Set Label} (hx : x ∈ below R N) (he : Eligible x) :
    BoxAt x (orbitScale 128 N) := by
  intro A hL hS
  have ht : x ∈ below Set.univ (max 1 N) :=
    mem_below.mpr ⟨Set.mem_univ _,(mem_below.mp hx).2.1.trans (le_max_right _ _),he.1⟩
  have heq : real (rationalize A) = RealCount.realMat A := by
    ext i j
    simp [real,rationalize,RealCount.realMat]
  rw [heq] at hS
  have hb := LocalLift.RealPlace.of_soluble (le_max_left _ _) ht he.2.1 hL hS
  by_cases hN : 1 ≤ N
  · rw [max_eq_right hN] at hb
    rw [scale_eq _ (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))]
    exact hb
  · obtain rfl : N = 0 := by omega
    norm_num [Flags.size,orbitScale, Real.zero_rpow] at hb ⊢
    exact hb

def shapes (q P N : ℕ) (R : Set Label) :
    Shapes q P (below R N) (orbitScale constant N) := by
  have h := bounded_group q P (one_scale N)
    (F := below R N) (fun _ hx he => uniform hx he)
  rw [show orbitScale constant N = 1296*orbitScale 128 N from mul_assoc _ _ _]
  exact h.some

theorem mem_W {R : Set Label} (hx : x ∈ below R N) (he : Eligible x) :
    o ∈ (W q P x).raw ↔ o ∈ raw q P x := mem_raw he (one_scale _) (uniform hx he)

theorem upper_label (hP : 17 ≤ P) (hx : x ∈ below Set.univ N)
    (hi : ¬UpperBound.Reducible x) (hr : ¬UpperBound.Repeated x) :
    UpperBound.Ordinary x (W 0 P x) := by
  have he : Eligible x := ⟨(mem_below.mp hx).2.2,hr,hi⟩
  exact ordinary hP he (one_scale N) (uniform hx he)

theorem strict_sound {m : ℕ} {u : Coverage.Quad m} (hu : Exhaust.Witnessed u)
    (hP : 17 ≤ P) (hx : x ∈ Exhaust.unitFamily u N) :
    (W q P x).Sound P x :=
  sound hP (eligible hu hx) (one_scale N) (uniform hx (eligible hu hx))

end TwoMarked.Mask
#print axioms TwoMarked.Mask.shapes
#print axioms TwoMarked.Mask.upper_label
#print axioms TwoMarked.Mask.strict_sound
