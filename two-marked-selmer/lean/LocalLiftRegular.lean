import ComparisonAdelicHaar
import QuarticTensorDisc
import RealCountQuarticRing
import OrbitKernel

/-! Haar-null exceptional loci for the actual sixteen tensor coordinates.
Bounded translates along a fixed direction leave the exceptional set
eventually, since restriction to that pencil is a nonzero polynomial. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit QuarticGap Filter Topology Metric MeasureTheory
open Polynomial hiding eval

variable {K : Type} [Field K] [CharZero K]

def direction (R : Type) [CommRing R] := B0 (0 : R) 0 0 1

lemma direction_disc : disc (firstQuartic (direction K)) ≠ 0 := by
  change disc (quarticOf (B0 (0:K) 0 0 1) 0) ≠ 0
  rw [disc_B0]
  norm_num [weier,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

lemma first_scaled (B : Mat K) (c : K) :
    let q := firstQuartic B
    firstQuartic (c • B) = ⟨c^4*q.a,c^4*q.b,c^4*q.c,c^4*q.d,c^4*q.e⟩ := by
  apply ext_eval
  intro x y
  let v : Fin 4 → K := ![1,1,c,1]
  have h := firstQuartic_covariant (fun i => v i • (1 : Fin 4 → Orbit.Small K) i) B x y
  rw [transform_smul,transform_one,show ∏ i, v i = c by simp [Fin.prod_univ_four,v]] at h
  rw [h]
  simp [sub₀,sub₁,v,eval]
  ring

lemma disc_scaled (B : Mat K) (c : K) :
    disc (firstQuartic (c • B)) = c^24 * disc (firstQuartic B) := by
  rw [first_scaled]
  simp only [disc]
  ring

lemma finite_pencil (B : Mat K) :
    {t : K | disc (firstQuartic (B + t • direction K)) = 0}.Finite := by
  let M : Mat K[X] := Matrix.of fun i j => C (direction K i j) + X * C (B i j)
  let F := disc (firstQuartic M)
  have he (u : K) : F.eval u = disc (firstQuartic (direction K + u • B)) := by
    have hm : (evalRingHom u).mapMatrix M = direction K + u • B := by
      ext; simp [M]; rw [mul_comm]
    change evalRingHom u (disc (firstQuartic M)) = _
    rw [map_disc,map_firstQuartic,hm]
  have hn : F ≠ 0 := by
    intro hz
    have h := he 0
    rw [zero_smul,add_zero,hz,Polynomial.eval_zero] at h
    exact direction_disc h.symm
  apply (Set.finite_singleton (0:K) |>.union ((finite_setOfPred_isRoot hn).image Inv.inv)).subset
  intro t ht
  by_cases ht' : t=0
  · exact Or.inl ht'
  right
  refine ⟨t⁻¹,?_,inv_inv _⟩
  change F.eval t⁻¹ = 0
  rw [he,show direction K + t⁻¹ • B = t⁻¹ • (B + t • direction K) by
    rw [smul_add,inv_smul_smul₀ ht',add_comm],disc_scaled,show disc (firstQuartic (B + t • direction K)) = 0 from ht,mul_zero]

section Measure
variable {T : Type} [NormedAddCommGroup T] [ProperSpace T] [MeasurableSpace T]
  [BorelSpace T]

theorem ae_of_shifts (μ : Measure T) [μ.IsAddHaarMeasure] {s : Set T} (hs : MeasurableSet s)
    (v : ℕ → T) {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M) (hf : ∀ z, {n | z+v n ∈ s}.Finite) :
    μ s = 0 := by
  let A (n : ℕ) := s ∩ closedBall (0:T) n
  have hall : s = ⋃ n, A n := by
    ext z
    exact ⟨fun hz => Set.mem_iUnion.mpr ⟨⌈‖z‖⌉₊,hz,mem_closedBall_zero_iff.mpr (Nat.le_ceil _)⟩,
      fun hz => (Set.mem_iUnion.mp hz).elim fun _ ha => ha.1⟩
  rw [hall]
  apply measure_iUnion_null
  intro n
  let U (m : ℕ) := (fun x => x + v m) ⁻¹' A n
  have hmeas (m : ℕ) : MeasurableSet (U m) :=
    (hs.inter measurableSet_closedBall).preimage (measurable_id.add_const (v m))
  have hsub (m : ℕ) : U m ⊆ closedBall (0:T) (n+M) := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    have hz' : ‖z+v m‖ ≤ n := mem_closedBall_zero_iff.mp hz.2
    rw [show z = z+v m-v m from (add_sub_cancel_right z _).symm]
    exact (norm_sub_le _ _).trans (add_le_add hz' (hv m))
  have hlim (z : T) : ∀ᶠ m in atTop, z ∈ U m ↔ z ∈ (∅ : Set T) := by
    obtain ⟨N,hN⟩ := (hf z).bddAbove
    filter_upwards [eventually_gt_atTop N] with m hm
    exact iff_of_false (fun hz => hm.not_ge (hN hz.1)) (Set.notMem_empty _)
  have h := tendsto_measure_of_tendsto_indicator atTop hmeas measurableSet_closedBall
    (measure_closedBall_lt_top (μ:=μ)).ne (Eventually.of_forall hsub) hlim
  simp only [U,measure_preimage_add_right,measure_empty] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

end Measure


abbrev Slots := Fin 4 × Fin 4

def matrixOf {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L) (z : Slots → R) : Mat L :=
  Matrix.of fun i j => φ (z (i,j))

section Haar

variable {R L : Type} [NormedCommRing R] [ProperSpace R]
  [MeasurableSpace R] [BorelSpace R] [NormedField L] [CharZero L]

omit [ProperSpace R] [MeasurableSpace R] [BorelSpace R] [CharZero L] in
lemma matrix_continuous {φ : R →+* L} (hc : Continuous φ) : Continuous (matrixOf φ) := by
  unfold matrixOf
  fun_prop

theorem ae_regular (μ : Measure (Slots → R)) [μ.IsAddHaarMeasure]
    {φ : R →+* L} (hc : Continuous φ) (u : ℕ → R) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hi : Function.Injective (fun n => φ (u n))) :
    ∀ᵐ z ∂μ, ∀ i, disc (quarticOf (matrixOf φ z) i) ≠ 0 := by
  suffices hh : ∀ᵐ z ∂μ, disc (firstQuartic (matrixOf φ z)) ≠ 0 by
    filter_upwards [hh] with z hz
    intro i
    rw [disc_quarticOf_eq _ i 0]
    exact hz
  let d : Slots → R := fun ij => direction R ij.1 ij.2
  let v (n : ℕ) := u n • d
  have hv (n : ℕ) : ‖v n‖ ≤ ‖d‖ :=
    (norm_smul_le (u n) d).trans (mul_le_of_le_one_left (norm_nonneg _) (hu n))
  have hm (z : Slots → R) (n : ℕ) :
      matrixOf φ (z+v n) = matrixOf φ z + φ (u n) • direction L := by
    ext i j
    have hh : φ (d (i,j)) = direction L i j := by
      fin_cases i <;> fin_cases j <;> simp [d,direction,B0]
    simp only [matrixOf,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,v,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,map_add,map_mul,hh]
  rw [ae_iff]
  simp only [not_not]
  apply ae_of_shifts μ _ v hv
  · intro z
    refine ((finite_pencil (matrixOf φ z)).preimage hi.injOn).subset ?_
    intro n hn
    change disc (firstQuartic (matrixOf φ (z+v n))) = 0 at hn
    rwa [hm] at hn
  · exact (isClosed_eq (ContinuousQuartic.continuous_firstQuartic.comp
      (matrix_continuous hc)).disc continuous_const).measurableSet

end Haar

theorem ae_real_regular :
    ∀ᵐ z : Slots → ℝ, ∀ i, disc (quarticOf (Matrix.of (fun j k => z (j,k))) i) ≠ 0 := by
  refine ae_regular volume (φ:=RingHom.id ℝ) continuous_id (fun n => (n+1:ℝ)⁻¹) ?_ ?_
  · intro n
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  · intro n m h
    exact Nat.cast_injective (R:=ℝ) (add_right_cancel (inv_injective h))

open scoped TwoMarked.Comparison.PadicBox

theorem ae_padic_regular {p : ℕ} [Fact p.Prime] (μ : Measure (Slots → ℤ_[p])) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ, ∀ i, disc (quarticOf (Matrix.of (fun j k => (z (j,k) : ℚ_[p]))) i) ≠ 0 := by
  refine ae_regular μ (φ:=algebraMap ℤ_[p] ℚ_[p]) continuous_subtype_val
    (fun n => (n : ℤ_[p])) (fun n => PadicInt.norm_le_one _) ?_
  intro n m h
  simpa using h

end TwoMarked.LocalLift

#print axioms TwoMarked.LocalLift.ae_real_regular
#print axioms TwoMarked.LocalLift.ae_padic_regular
