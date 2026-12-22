import ComparisonAdelicDiagonal
import ComparisonLabel
import RealCountGrid
import Exhaust

/-! The diagonal theorem on actual height windows and p-adic label tests.
    All residue classes are counted among nonsingular labels. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor
open RealCount Coverage Exhaust
attribute [local instance] Place.top Place.meas Place.single Place.prob

variable {m : ℕ} (u : Quad m)

def realRadius (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 24 : ℝ)

theorem realRadius_tends : Tendsto realRadius atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp tendsto_natCast_atTop_atTop

theorem realRadius_pos {N : ℕ} (hN : 0 < N) : 0 < realRadius N := by
  unfold realRadius
  positivity

theorem realRadius_pow (N : ℕ) :
    realRadius N ^ Fintype.card Index = (N : ℝ) ^ (2/3 : ℝ) := by
  rw [realRadius, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [Index]

def realGrid : Grid Index where
  R := realRadius
  den N := ((unitFamily u N).card : ℝ) / realRadius N ^ Fintype.card Index
  arch := 12
  trunc k := gridWeight (k+1)

/-- The archimedean unfolding target. -/
def RealMass : Prop :=
  Tendsto (fun n => ∫ x, gridWeight n x) atTop (𝓝 (12 * Covolume.factorReal))

theorem realGrid_nonneg : ∀ j x, 0 ≤ (realGrid u).trunc j x :=
  fun _ _ => gridWeight_nonneg _ _


theorem realGrid_density [NeZero m] :
    Tendsto (realGrid u).den atTop (𝓝 (12 * (1 / (m:ℝ)^4))) := by
  have h := Frequency.tendsto_denominator.mul (Frequency.tendsto_residue m u)
  refine h.congr' ?_
  filter_upwards [Frequency.tendsto_denominator.eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 12))] with N hN
  have hp : ((below Set.univ N).card : ℝ) ≠ 0 := by
    intro hz
    change 0 < ((below Set.univ N).card : ℝ) / _ at hN
    simp [hz] at hN
  simp only [realGrid, realRadius_pow, unitFamily, filter_cut, Finset.mem_singleton,
    allLabels, red]
  rw [div_mul_div_comm, mul_comm ((N : ℝ) ^ _), mul_div_mul_left _ _ hp]


theorem realGrid_sound [NeZero m] (ht : RealMass) :
    (realGrid u).Sound (1 / (m:ℝ)^4) := by
  have hp : 0 < m := NeZero.pos _
  refine ⟨by norm_num [realGrid],by positivity,realRadius_tends,realGrid_density u,?_,?_⟩
  · intro j
    exact ⟨(j + 1 : ℕ),8,gridWeight_vanish _,gridWeight_bound _,
      ae_gridWeight _ (Nat.succ_ne_zero _)⟩
  · exact Filter.Tendsto.comp ht (tendsto_add_atTop_nat 1)

theorem tests_sound [NeZero m] (ht : RealMass) (q : ℕ) {P : ℕ} (hm : m ≤ P) :
    (realGrid u).Sound (labelDensity (tests u q) P) := by
  rw [tests_density u q hm]
  exact realGrid_sound u ht


/-- The actual finite lattice weights. No class-counting or chart
    hypothesis enters this definition. -/
def latticeWeights (k : ℕ → ℕ) : Weights Index where
  a N := if 0 < (realGrid u).R N ∧ 0 < (realGrid u).den N then
    truncAt (realGrid u) (k N) N else 0
  nn N x := by
    split
    · next h =>
      exact div_nonneg (div_nonneg (realGrid_nonneg u _ _) (pow_nonneg h.1.le _)) h.2.le
    · exact le_rfl
  sum N := by
    split
    · next h =>
      exact summable_of_hasFiniteSupport (finite_truncAt_of_bound _ _ h.1
        (gridWeight_vanish (k N + 1)))
    · exact summable_zero

theorem latticeWeights_apply (k : ℕ → ℕ) {N : ℕ} (hN : 0 < N) (z : Index → ℤ) :
    (latticeWeights u k).a N z =
      gridWeight (k N + 1) (fun i => (z i : ℝ) / realRadius N) /
      ((unitFamily u N).card : ℝ) := by
  have hp := realRadius_pos hN
  by_cases hc : (unitFamily u N).card = 0
  · simp [latticeWeights, realGrid, hc]
  have hc' : 0 < (unitFamily u N).card := Nat.pos_of_ne_zero hc
  have hd : 0 < (realGrid u).den N := div_pos (by exact_mod_cast hc') (pow_pos hp _)
  simp only [latticeWeights, ite_eq_left (show 0 < (realGrid u).R N ∧
    0 < (realGrid u).den N from ⟨hp,hd⟩)]
  exact div_div_div_cancel_right₀ (pow_pos hp (Fintype.card Index)).ne' _ _


variable {P q : ℕ} [NeZero m]

/-- A single choice works across the entire finite sieve, including
    the unrestricted count and every subsequent auxiliary block. -/
theorem lattice_diagonal (ht : RealMass) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ N, k N ≤ v N) ∧
      (Monotone v → Monotone k) ∧ ∀ q P : ℕ, m ≤ P →
      GoodCut (realGrid u) (labelDensity (tests u q) P) k := by
  obtain ⟨k,hk,he,hm⟩ := diagonal (realGrid_sound u ht) hv
  refine ⟨k,hk.grows,he,hm,fun q P hp => ?_⟩
  rw [tests_density u q hp]
  exact hk

theorem lattice_sound (ht : RealMass) (hm : m ≤ P) (hl : LocalInput (tests u q) P q)
    {k : ℕ → ℕ} (hk : GoodCut (realGrid u) (labelDensity (tests u q) P) k) :
    (data (tests u q) (latticeWeights u k)).Sound P q :=
  diagonal_sound _ hl (tests_sound u ht q hm) (realGrid_nonneg u) hk

#print axioms realGrid_sound
#print axioms latticeWeights_apply
#print axioms lattice_diagonal
#print axioms lattice_sound

end TwoMarked.Comparison.Tensor
