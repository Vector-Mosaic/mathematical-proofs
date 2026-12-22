import QuarticGap
import GlueScalar
import GlueCoset

/-!
# Compact normalized matrices and projective cosets

Finiteness is uniform in the tensor once there is a common positive
lower bound on the four discriminant norms.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open TwoMarked.Orbit TwoMarked.Glue
variable {p : ℕ} [Fact p.Prime]

/-- A common projective gap bound on the four factors. -/
def Bounded (r : ℝ) (g : G' ℚ_[p]) : Prop :=
  ∀ i a b, r * ‖g.val i a b‖^4 ≤ ‖(g.val i).det‖^2

def chartDomain (r : ℝ) (m : Orbit.Small ℚ_[p]) : Prop :=
  (∀ a b, ‖m a b‖ ≤ 1) ∧ r ≤ ‖m.det‖^2

theorem normalize_bound {r : ℝ} {m : Orbit.Small ℚ_[p]} (hm : m.det ≠ 0)
    (h : ∀ a b, r * ‖m a b‖^4 ≤ ‖m.det‖^2) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ chartDomain r (u • m) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin 2 × Fin 2 => ‖m z.1 z.2‖) Finset.univ_nonempty
  have hmax (a b : Fin 2) : ‖m a b‖ ≤ ‖m z.1 z.2‖ := hz (a,b) (Finset.mem_univ _)
  have h₀ : m z.1 z.2 ≠ 0 := by
    intro he
    have hzero (i j) : m i j = 0 := norm_le_zero_iff.mp (by simpa [he] using hmax i j)
    simp [Matrix.det_fin_two,hzero] at hm
  refine ⟨(m z.1 z.2)⁻¹, inv_ne_zero h₀, fun i j => ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr h₀), mul_one]
    exact hmax i j
  · rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_inv,
      mul_pow, ← pow_mul, inv_pow, le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr h₀) (2*2)), mul_comm]
    exact h _ _

theorem unit_coset {g : G' ℚ_[p]} (h : Bounded 1 g) : project g ∈ K p := by
  rw [project_mem_K_iff]
  intro i
  obtain ⟨u,_,hu,hd⟩ := normalize_bound (g.isUnit_det i).ne_zero (h i)
  refine ⟨u,hu,le_antisymm ?_ ?_⟩
  · rw [Matrix.det_fin_two]
    exact LocalLift.sub_le (LocalLift.mul_le (hu _ _) (hu _ _)) (LocalLift.mul_le (hu _ _) (hu _ _))
  · exact le_of_sq_le_sq (by simpa using hd) (norm_nonneg _)

theorem compactDomain (p : ℕ) [Fact p.Prime] (r : ℝ) :
    IsCompact {m : Orbit.Small ℚ_[p] | chartDomain r m} := by
  have H : IsCompact {m : Orbit.Small ℚ_[p] | ∀ a b, ‖m a b‖ ≤ 1} := by
    have h : IsCompact {x : ℚ_[p] | ‖x‖ ≤ 1} := by
      simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0:ℚ_[p]) 1
    exact isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => h))
  exact H.inter_right (isClosed_le continuous_const (continuous_id.matrix_det.norm.pow 2))

theorem openUnit (p : ℕ) [Fact p.Prime] :
    IsOpen {m : Orbit.Small ℚ_[p] | LocalUnit m} := by
  have ha : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0:ℚ_[p]) (one_ne_zero (α := ℝ))
  have hd : IsOpen {x : ℚ_[p] | ‖x‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using
      IsUltrametricDist.isOpen_sphere (0:ℚ_[p]) (one_ne_zero (α := ℝ))
  have ha' : IsOpen {m : Orbit.Small ℚ_[p] | ∀ a b, ‖m a b‖ ≤ 1} := by
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    apply isOpen_iInter_of_finite
    intro b
    exact ha.preimage (by fun_prop : Continuous (fun m : Orbit.Small ℚ_[p] => m a b))
  exact ha'.inter (hd.preimage continuous_id.matrix_det)

theorem chart_ratio {x y z : Orbit.Small ℚ_[p]} {u v : ℚ_[p]}
    (hx : IsUnit x.det) (hu : u ≠ 0)
    (hx' : LocalUnit ((u • x) * z)) (hy' : LocalUnit ((v • y) * z)) :
    LocalUnit ((v/u) • (y*x⁻¹)) := by
  have h : IsUnit ((u • x) * z).det := by
    rw [isUnit_iff_ne_zero, ← norm_pos_iff,hx'.2]
    exact one_pos
  have he : ((v/u) • (y*x⁻¹)) * ((u • x) * z) = (v • y) * z := by
    rw [← mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_cancel₀ _ hu,
      mul_assoc, Matrix.nonsing_inv_mul x hx, mul_one]
  have ht := hy'.mul hx'.inv
  rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ h] at ht
  exact ht

abbrev Tuple (p : ℕ) [Fact p.Prime] := Fin 4 → Orbit.Small ℚ_[p]

/-- The chart centered at z. The center need not come from a lift. -/
def chart (z : Tuple p) : Set (Tuple p) := {x | ∀ i, LocalUnit (x i * (z i)⁻¹)}

theorem open_chart (z : Tuple p) : IsOpen (chart z) := by
  simp only [chart,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (openUnit p).preimage ((continuous_apply i).matrix_mul continuous_const)

theorem finite_charts (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset (Tuple p), {x | ∀ i, chartDomain r (x i)} ⊆ ⋃ z ∈ t, chart z := by
  have H : IsCompact {x : Tuple p | ∀ i, chartDomain r (x i)} :=
    isCompact_pi_infinite (fun _ => compactDomain p r)
  apply H.elim_finite_subcover chart open_chart
  intro x hx
  apply Set.mem_iUnion.mpr
  refine ⟨x, fun i => ?_⟩
  have hd : IsUnit (x i).det := by
    rw [isUnit_iff_ne_zero]
    intro hd
    have hh := (hx i).2
    simp [hd] at hh
    exact hr.not_ge hh
  rw [Matrix.mul_nonsing_inv _ hd]
  exact LocalUnit.one

/-- All normalized representatives meeting one chart give the same coset. -/
def chartCosets (z : Tuple p) : Set (LocalCoset p) :=
  {q | ∃ (g : G' ℚ_[p]) (u : Fin 4 → ℚ_[p]), localClass (project g) = q ∧
    (∀ i, u i ≠ 0) ∧ (fun i => u i • g.val i) ∈ chart z}

theorem chartCosets_subsingleton (z : Tuple p) : (chartCosets z).Subsingleton := by
  rintro _ ⟨g,u,rfl,hu,hg⟩ _ ⟨h,v,rfl,_,hh⟩
  rw [localClass_eq_iff, ← map_inv, ← map_mul, project_mem_K_iff]
  exact fun i => ⟨v i/u i,chart_ratio (g.isUnit_det i) (hu i) (hg i) (hh i)⟩

def boundedCosets (p : ℕ) [Fact p.Prime] (r : ℝ) : Set (LocalCoset p) :=
  (fun g : G' ℚ_[p] => localClass (project g)) '' {g | Bounded r g}

theorem finite_bounded (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 0 < r) :
    (boundedCosets p r).Finite := by
  obtain ⟨t,ht⟩ := finite_charts p hr
  apply (t.finite_toSet.biUnion (t := chartCosets) (fun z _ => (chartCosets_subsingleton z).finite)).subset
  rintro q ⟨g,hg,rfl⟩
  choose u hu hh using fun i => normalize_bound (g.isUnit_det i).ne_zero (hg i)
  obtain ⟨z,hz,hc⟩ := Set.mem_iUnion₂.mp (ht (show (fun i => u i • g.val i) ∈
    {x : Tuple p | ∀ i, chartDomain r (x i)} from hh))
  exact Set.mem_iUnion₂.mpr ⟨z,hz,g,u,rfl,hu,hc⟩

end TwoMarked.QuarticGap
