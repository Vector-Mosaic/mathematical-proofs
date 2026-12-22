import JacobianPatch
import LocalLiftRegular

/-! # The exceptional equations at each place

A vertical line in label space meets the discriminant in finitely many
points. The fourth difference in the third Weierstrass coefficient is
the nonzero constant −648. In tensor space the other exceptional equation
is the determinant, so the characteristic polynomial provides the line test. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical
namespace TwoMarked.Exceptional
open Orbit Jacobian LocalLift SectionAtlas Comparison.Tensor QuarticGap Polynomial

section Pencil
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem difference (a r s : K) :
    (weier a 2 r s).Δ + (weier a (-2) r s).Δ -
      4 * ((weier a 1 r s).Δ + (weier a (-1) r s).Δ) +
        6 * (weier a 0 r s).Δ = -648 := by
  have h (d e : K) :
      let W := fun b => (⟨a,0,b,d,e⟩ : WeierstrassCurve K)
      (W 2).Δ + (W (-2)).Δ - 4 * ((W 1).Δ + (W (-1)).Δ) + 6 * (W 0).Δ = -648 := by
    simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  exact h (r*s + r*(-r-s) + s*(-r-s)) (-(r*s*(-r-s)))

theorem finitely_singular (a r s : K) : {b | (weier a b r s).Δ = 0}.Finite := by
  let V : WeierstrassCurve K[X] :=
    ⟨C a,0,X,C (r*s+r*(-r-s)+s*(-r-s)),C (-(r*s*(-r-s)))⟩
  have he (t : K) : (V.Δ).eval t = (weier a t r s).Δ := by
    change (evalRingHom t) (WeierstrassCurve.Δ _) = _
    rw [← WeierstrassCurve.map_Δ]
    congr 1
    ext <;> simp [weier,V]
  have hne : V.Δ ≠ 0 := by
    intro h
    have hz (t : K) : (weier a t r s).Δ = 0 := by rw [← he,h,Polynomial.eval_zero]
    have heq := difference a r s
    norm_num [hz] at heq
  exact (finite_setOfPred_isRoot hne).subset fun t ht => (he t).trans ht

end Pencil

section General
variable {R K : Type} [NormedCommRing R] [ProperSpace R] [MeasurableSpace R]
    [BorelSpace R] [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {φ : R →+* K} (hc : Continuous φ) (u : ℕ → R)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hi : Function.Injective (fun n => φ (u n)))

include hc hu hi

theorem ae_delta (μ : Measure (Y R)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (modelAt (φ ∘ x)).Δ ≠ 0 := by
  let f := fun x : Y R => scale (4 : K) (φ ∘ x)
  let v := fun n => (Pi.single (1 : Fin 4) (u n) : Y R)
  have hv (n) : ‖v n‖ ≤ 1 := by unfold v; rw [Pi.norm_single];exact hu n
  have hcont : Continuous f := (scale (4:K)).continuous.comp
    (continuous_pi fun i => hc.comp (continuous_apply i))
  have hm : Continuous fun x : Y R => (modelAt (φ ∘ x)).Δ := by
    have hn (i) : Continuous (fun x => f x i) := (continuous_apply i).comp hcont
    change Continuous (fun x => (weier (f x 0) (f x 1) (f x 2) (f x 3)).Δ)
    simp only [weier,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    fun_prop
  rw [ae_iff]
  simp only [not_not]
  refine ae_of_shifts μ (isClosed_eq hm continuous_const).measurableSet v hv ?_
  intro x
  let g (n) := f (x + v n) 1
  have hin : Function.Injective g := by
    intro i j h
    simp [g,f,scale,Matrix.mulVec_diagonal,v] at h
    exact hi h
  have hx (i : Fin 4) (hi : i ≠ 1) (n : ℕ) : f (x + v n) i = f x i := by
    simp [f,v,scale,Matrix.mulVec_diagonal,hi]
  refine ((finitely_singular (f x 0) (f x 2) (f x 3)).preimage hin.injOn).subset ?_
  intro n h
  change (weier (f (x + v n) 0) (g n) (f (x + v n) 2) (f (x + v n) 3)).Δ = 0 at h
  rw [hx 0 (by decide),hx 2 (by decide),hx 3 (by decide)] at h
  exact h

theorem ae_separate (μ : Measure (Y R)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, scale (4:K) (φ ∘ x) 2 + 2*scale (4:K) (φ ∘ x) 3 ≠ 0 := by
  let f := fun x : Y R => scale (4 : K) (φ ∘ x)
  let v := fun n => (Pi.single (2 : Fin 4) (u n) : Y R)
  have hv (n) : ‖v n‖ ≤ 1 := by unfold v; rw [Pi.norm_single];exact hu n
  have hcont : Continuous f := (scale (4:K)).continuous.comp
    (continuous_pi fun i => hc.comp (continuous_apply i))
  have hm : Continuous fun x => f x 2 + 2*f x 3 :=
    ((continuous_apply 2).comp hcont).add (continuous_const.mul ((continuous_apply 3).comp hcont))
  rw [ae_iff]
  simp only [not_not]
  refine ae_of_shifts μ (isClosed_eq hm continuous_const).measurableSet v hv ?_
  intro x
  let g (n) := f (x + v n) 2 + 2*f (x + v n) 3
  have hin : Function.Injective g := by
    intro i j h
    simp [g,f,scale,Matrix.mulVec_diagonal,v] at h
    exact hi h
  exact (finite_singleton (0:K)).preimage (f := g) hin.injOn

theorem ae_labels (μ : Measure (Y R)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, Good (φ ∘ x) := by
  filter_upwards [ae_delta hc u hu hi μ, ae_separate hc u hu hi μ] with x h1 h2
  exact ⟨h1,h2⟩

omit [CompleteSpace K] [CharZero K] in
theorem ae_det (μ : Measure (Slots → R)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (matrixOf φ x).det ≠ 0 := by
  let v (n : ℕ) (ij : Slots) := if ij.1 = ij.2 then u n else 0
  have hv (n) : ‖v n‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro ij
    unfold v
    split
    · exact hu _
    · simp
  rw [ae_iff]
  simp only [not_not]
  refine ae_of_shifts μ (isClosed_eq (matrix_continuous hc).matrix_det
    continuous_const).measurableSet v hv ?_
  intro x
  refine ((finite_setOfPred_isRoot (-matrixOf φ x).charpoly_monic.ne_zero).preimage
    hi.injOn).subset ?_
  intro n hn
  change (-matrixOf φ x).charpoly.eval (φ (u n)) = 0
  have he : Matrix.scalar (Fin 4) (φ (u n)) - -matrixOf φ x = matrixOf φ (x + v n) := by
    rw [sub_neg_eq_add,add_comm]
    ext i j
    by_cases h : i = j <;> simp [matrixOf,Matrix.scalar_apply,v,h]
  rw [Matrix.eval_charpoly,he]
  exact hn

omit hc hu hi in
theorem good_of_det (B : Mat K) (hd : B.det ≠ 0) (hΔ : disc (firstQuartic B) ≠ 0) :
    Good (readLabel B) := by
  rw [Good,modelAt,scale_read,invariant_pack]
  obtain ⟨a,b,r,s,h⟩ : ∃ a b r s, label B = (a,b,r,s) := by
    exact ⟨_,_,_,_,rfl⟩
  rw [h]
  change disc (quarticOf B 0) ≠ 0 at hΔ
  rw [disc_quarticOf h] at hΔ
  rw [det_of_label h] at hd
  exact ⟨right_ne_zero_of_mul hΔ,hd⟩

theorem ae_tensors (μ : Measure (Slots → R)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, Good (readLabel (matrixOf φ x)) := by
  filter_upwards [ae_regular μ hc u hu hi, ae_det hc u hu hi μ] with x hΔ hd
  exact good_of_det _ hd (hΔ 0)

end General

open scoped TwoMarked.Comparison.PadicBox
open Comparison
variable (p : ℕ) [Fact p.Prime]

theorem padic_labels :
    ∀ᵐ x ∂PadicBox.μ p (Fin 4), Good (includeLabel p x) := by
  refine ae_labels (φ := algebraMap ℤ_[p] ℚ_[p]) continuous_subtype_val
    (fun n => (n : ℤ_[p])) (fun n => PadicInt.norm_le_one _) ?_ _
  intro i j
  simp

theorem padic_tensors :
    ∀ᵐ x ∂PadicBox.μ p Slots, Good (readLabel (padicMatrix x)) := by
  refine ae_tensors (φ := algebraMap ℤ_[p] ℚ_[p]) continuous_subtype_val
    (fun n => (n : ℤ_[p])) (fun n => PadicInt.norm_le_one _) ?_ _
  intro i j
  simp

theorem real_labels : ∀ᵐ x : Y ℝ, Good x := by
  refine ae_labels (φ := RingHom.id ℝ) continuous_id (fun n => (n+1:ℝ)⁻¹) ?_ ?_ _
  · intro n
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  · intro n m h
    exact Nat.cast_injective (R:=ℝ) (add_right_cancel (inv_injective h))

theorem real_tensors :
    ∀ᵐ x : Slots → ℝ, Good (readLabel (matrixOf (RingHom.id ℝ) x)) := by
  refine ae_tensors (φ := RingHom.id ℝ) continuous_id (fun n => (n+1:ℝ)⁻¹) ?_ ?_ _
  · intro n
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  · intro n m h
    exact Nat.cast_injective (R:=ℝ) (add_right_cancel (inv_injective h))

end TwoMarked.Exceptional
