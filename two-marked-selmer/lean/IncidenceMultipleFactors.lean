import IncidenceMultipleBasic
import IncidenceDecomposableBasic
import OrbitFiber

/-! # Eigenvectors from singular flags

If the right contraction of a flag is zero then its column pair is a
decomposable kernel vector. Otherwise that contraction is dual to the
row pair under the determinant form. Transposing exchanges the pairs.
-/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Matrix hiding J
open TwoMarked.Orbit (J Mat hi lo J_sq J_transpose)
variable {K : Type} [Field K]

private theorem orthogonal {x : Row K} (hx : x ≠ 0) {a b : K}
    (h : x 0 * a + x 1 * b = 0) :
    ∃ c : K, a = c * x 1 ∧ b = -(c * x 0) := by
  by_cases h₁ : x 1 = 0
  · have h₀ : x 0 ≠ 0 := by
      intro he
      exact hx (by funext i; fin_cases i <;> assumption)
    have ha : a = 0 := by simpa [h₀,h₁] using h
    exact ⟨-b / x 0, by simp [ha,h₁], by field_simp⟩
  · refine ⟨a / x 1, by field_simp, ?_⟩
    field_simp
    linear_combination h

private theorem polar {x y : Row K} (hx : x ≠ 0) (hy : y ≠ 0) {z : Fin 4 → K}
    (h : y 0 * z 0 + y 1 * z 1 = 0 ∧ y 0 * z 2 + y 1 * z 3 = 0 ∧
     x 0 * z 0 + x 1 * z 2 = 0 ∧ x 0 * z 1 + x 1 * z 3 = 0) :
    ∃ d : K, z = d • (J *ᵥ pureVec x y) := by
  obtain ⟨a,h₀,h₁⟩ := orthogonal hy h.1
  obtain ⟨b,h₂,h₃⟩ := orthogonal hy h.2.1
  have h' : x 0 * a + x 1 * b = 0 := by
    by_contra he
    apply hy
    funext i
    apply mul_left_cancel₀ he
    rw [Pi.zero_apply, mul_zero]
    fin_cases i
    · change (x 0 * a + x 1 * b) * y 0 = 0
      linear_combination -h.2.2.2 + x 0 * h₁ + x 1 * h₃
    · change (x 0 * a + x 1 * b) * y 1 = 0
      linear_combination h.2.2.1 - x 0 * h₀ - x 1 * h₂
  obtain ⟨d,rfl,rfl⟩ := orthogonal hx h'
  refine ⟨d, ?_⟩
  funext i
  fin_cases i <;>
    simp [h₀,h₁,h₂,h₃,J,dotProduct,Fin.sum_univ_four,pureVec,hi,lo] <;> ring

theorem Singular.polar_right {B : Tensor} {v : Frame K}
    (hv : Singular B v) (π : Equiv.Perm (Fin 4)) :
    ∃ d : K, Gram.«over» K (flat π B) *ᵥ pureVec (v (π 2)) (v (π 3)) =
      d • (J *ᵥ pureVec (v (π 0)) (v (π 1))) :=
  polar (hv.1 _) (hv.1 _) (hv.flat_rows π)

theorem decomposable_of_zero {X : Gram.IMat} {x y : Row K}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Gram.«over» K X *ᵥ pureVec x y = 0) :
    Decomposable K X := by
  refine ⟨pureVec x y,pureVec_ne hx hy,?_,fun i => ?_⟩
  · simp [pureVec,hi,lo]
    ring
  · simpa [Gram.«over»,mulVec,dotProduct] using congrFun h i

theorem Singular.polar_ne {B : Tensor} {v : Frame K}
    (hv : Singular B v) (π : Equiv.Perm (Fin 4)) (hn : ¬ Decomposable K (flat π B)) :
    ∃ d : K, d ≠ 0 ∧ Gram.«over» K (flat π B) *ᵥ pureVec (v (π 2)) (v (π 3)) =
      d • (J *ᵥ pureVec (v (π 0)) (v (π 1))) := by
  obtain ⟨d,hd⟩ := hv.polar_right π
  refine ⟨d,?_,hd⟩
  rintro rfl
  exact hn (decomposable_of_zero (hv.1 _) (hv.1 _) (hd.trans (zero_smul _ _)))

theorem Singular.eigen {B : Tensor} {v : Frame K}
    (hv : Singular B v) (π : Equiv.Perm (Fin 4))
    (hn : ∀ σ, ¬ Decomposable K (flat σ B)) :
    ∃ l : K, l ≠ 0 ∧
      Gram.shift (flat π B) l *ᵥ pureVec (v (π 0)) (v (π 1)) = 0 := by
  obtain ⟨d,hd,h⟩ := hv.polar_ne π (hn π)
  obtain ⟨e,he,h'⟩ := hv.polar_ne (flipSlots π) (hn _)
  rw [flat_flip] at h'
  change (Gram.«over» K (flat π B))ᵀ *ᵥ pureVec (v (π 0)) (v (π 1)) =
    e • (J *ᵥ pureVec (v (π 2)) (v (π 3))) at h'
  refine ⟨e*d,mul_ne_zero he hd,?_⟩
  rw [Gram.shift,sub_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,h',
    mulVec_smul,mulVec_mulVec,J_sq,one_mulVec,mulVec_smul,h,smul_smul,sub_self]

theorem pureVec_J (x y z t : Row K) :
    pureVec x y ⬝ᵥ J *ᵥ pureVec z t = wedge x z * wedge y t := by
  simp [pureVec,dotProduct,mulVec,J,hi,lo,Fin.sum_univ_four,wedge]
  ring

private theorem scale_if_parallel {x y : Row K} (hy : y ≠ 0) (h : wedge x y = 0) :
    ∃ c : K, x = c • y := by
  unfold wedge at h
  obtain ⟨c,h₁,h₀⟩ := orthogonal hy (a := x 1) (b := -(x 0)) (by linear_combination -h)
  refine ⟨c,?_⟩
  funext i
  fin_cases i
  · exact neg_injective h₀
  · exact h₁

private theorem pureVec_parallel {x y z t : Row K} (hz : z ≠ 0) (ht : t ≠ 0)
    (hx : wedge x z = 0) (hy : wedge y t = 0) :
    ∃ c : K, pureVec x y = c • pureVec z t := by
  obtain ⟨a,rfl⟩ := scale_if_parallel hz hx
  obtain ⟨b,rfl⟩ := scale_if_parallel ht hy
  refine ⟨a * b,?_⟩
  funext i
  simp [pureVec]
  ring

theorem Singular.common_columns {B : Tensor} {v w : Frame K}
    (hv : Singular B v) (hw : Singular B w) (π : Equiv.Perm (Fin 4))
    (hn : ¬ Decomposable K (flat π B))
    (h₂ : wedge (v (π 2)) (w (π 2)) = 0)
    (h₃ : wedge (v (π 3)) (w (π 3)) = 0) :
    wedge (v (π 0)) (w (π 0)) = 0 := by
  obtain ⟨c,hc⟩ := pureVec_parallel (hw.1 _) (hw.1 _) h₂ h₃
  obtain ⟨d,hd,h⟩ := hv.polar_ne π hn
  obtain ⟨e,h'⟩ := hw.polar_right π
  rw [hc,mulVec_smul,h'] at h
  have ht (u : Row K) : wedge (w (π 0)) (v (π 0)) * wedge u (v (π 1)) = 0 := by
    have htest := congrArg (fun z => pureVec (w (π 0)) u ⬝ᵥ z) h
    simp only [dotProduct_smul,pureVec_J,smul_eq_mul] at htest
    have hz : wedge (w (π 0)) (w (π 0)) = 0 := by simp [wedge,mul_comm]
    simpa [hz,hd] using htest.symm
  by_contra hh
  have hne : wedge (w (π 0)) (v (π 0)) ≠ 0 := by
    unfold wedge at hh ⊢
    intro he
    exact hh (by linear_combination -he)
  apply hv.1 (π 1)
  funext j
  fin_cases j
  · simpa [wedge,unit] using (mul_eq_zero.mp (ht (unit 1))).resolve_left hne
  · simpa [wedge,unit] using (mul_eq_zero.mp (ht (unit 0))).resolve_left hne

end TwoMarked.Incidence.Geometric
