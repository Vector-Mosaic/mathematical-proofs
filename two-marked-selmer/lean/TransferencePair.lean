import TransferenceQuartic
import QuarticTensorBound
import OrbitKernel

/-! # Passing from two integral tensors to real quartic transformations -/

namespace TwoMarked.Orbit

variable {K F : Type} [CommRing K] [CommRing F]

theorem map_pair (φ : K →+* F) (a b : Small K) :
    φ.mapMatrix (pair a b) = pair (φ.mapMatrix a) (φ.mapMatrix b) := by
  ext i j
  exact map_mul φ _ _

theorem map_transform (φ : K →+* F) (g : Fin 4 → Small K) (B : Mat K) :
    φ.mapMatrix (transform g B) = transform (fun i => φ.mapMatrix (g i)) (φ.mapMatrix B) := by
  have ht (M : Mat K) : φ.mapMatrix M.transpose = (φ.mapMatrix M).transpose := rfl
  rw [transform, map_mul, map_mul, ht, map_pair, map_pair]
  rfl

end TwoMarked.Orbit

namespace TwoMarked.QuarticGap

open TwoMarked.Orbit

section Covariance
variable {K : Type} [Field K]

/-- The factor may be minus one because the four signed determinants
are squared in the formula for the quartic. -/
theorem quartic_covariance (g : Fin 4 → Orbit.Small K) (B : Mat K)
    (hg : (factor g)^2 = 1) (i : Fin 4) :
    Transforms (g i) (quarticOf B i) (quarticOf (transform g B) i) := by
  let h := reroute g i
  have he : ((h 0).det * ((h 2).det * (h 3).det * (h 1).det))^2 = 1 := by
    rw [← hg, ← reroute_factor g i, factor]
    unfold h
    ring
  rw [quarticOf, quarticOf, orient_transform, ← reroute_front g i]
  intro x y
  rw [firstQuartic_covariant, ← mul_assoc, ← mul_pow, he, one_mul]
  rfl

/-- Divide the action by p² in a slot different from the slot being
tested. The selected matrix and the remaining two slots are unchanged. -/
theorem opposite_covariance {g : Fin 4 → Orbit.Small K} {B B' : Mat K} {p : K}
    (hp : p ≠ 0) (hd : ∀ j, (g j).det^2 = p^2) (he : transform g B = p^2 • B')
    (i : Fin 4) : Transforms (g i) (quarticOf B i) (quarticOf B' i) := by
  obtain ⟨c, hc, hi⟩ : ∃ c : Fin 4 → K, (∏ j, c j) = (p^2)⁻¹ ∧ c i = 1 := by
    by_cases e : i = 0
    · exact ⟨![1, (p^2)⁻¹,1,1], by simp [Fin.prod_univ_four], by simp [e]⟩
    · refine ⟨![(p^2)⁻¹,1,1,1], by simp [Fin.prod_univ_four], ?_⟩
      fin_cases i <;> first | rfl | exact (e rfl).elim
  let h : Fin 4 → Orbit.Small K := fun j => c j • g j
  have ht : transform h B = B' := by
    unfold h
    rw [transform_smul, hc, he, inv_smul_smul₀ (pow_ne_zero 2 hp)]
  have hf : (factor h)^2 = 1 := by
    unfold factor h
    simp only [Matrix.det_smul, Fintype.card_fin, mul_pow, hd]
    calc
      _ = (∏ j, c j)^4 * p^8 := by rw [Fin.prod_univ_four]; ring
      _ = _ := by rw [hc]; field_simp
  have hq := quartic_covariance h B hf i
  rw [ht, show h i = g i by unfold h; rw [hi, one_smul]] at hq
  exact hq

end Covariance

noncomputable def toReal (B : Orbit.Mat ℤ) := (Int.castRingHom ℝ).mapMatrix B

theorem integral_pair_bound {g : Fin 4 → Orbit.Small ℤ} {B B' : Mat ℤ} {p : ℕ} {U : ℝ}
    (hp : p ≠ 0) (hd : ∀ i, |(g i).det| = p)
    (he : transform g B = (p : ℤ)^2 • B')
    (hb : ∀ i j, |(B i j : ℝ)| ≤ U) (hb' : ∀ i j, |(B' i j : ℝ)| ≤ U)
    (i : Fin 4) (j k : Fin 2) :
    ‖disc (quarticOf (toReal B) i)‖ * |(g i j k : ℝ)|^4 ≤
      (10 : ℝ)^12 * (359424*U^4)^6 * (p : ℝ)^2 := by
  let φ := Int.castRingHom ℝ
  let G (i : Fin 4) := φ.mapMatrix (g i)
  have h₁ (t : Fin 4) : ‖(G t).det‖ = (p : ℝ) := by
    rw [show G t = φ.mapMatrix (g t) by rfl, ← RingHom.map_det, Real.norm_eq_abs]
    change |((g t).det : ℝ)| = p
    exact_mod_cast hd t
  have h₂ (t : Fin 4) : (G t).det^2 = (p : ℝ)^2 := by
    rw [← h₁ t, Real.norm_eq_abs, sq_abs]
  have h₃ : transform G (toReal B) = (p : ℝ)^2 • toReal B' := by
    rw [show transform G (toReal B) = φ.mapMatrix (transform g B) from
      (map_transform φ g B).symm, he]
    ext k l
    change (((p : ℤ)^2 * B' k l : ℤ) : ℝ) = (p : ℝ)^2 * (B' k l : ℝ)
    push_cast
    rfl
  have hq := opposite_covariance (by exact_mod_cast hp : (p : ℝ) ≠ 0) h₂ h₃ i
  have hg : (G i).det ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁]; exact_mod_cast hp)
  have h₄ : ∀ s t, ‖toReal B s t‖ ≤ U := fun s t => (Real.norm_eq_abs _).le.trans (hb s t)
  have h₅ : ∀ s t, ‖toReal B' s t‖ ≤ U := fun s t => (Real.norm_eq_abs _).le.trans (hb' s t)
  have h := entry_bound hq hg (coeffBound_quarticOf h₄ i) (coeffBound_quarticOf h₅ i) j k
  rw [h₁, Real.norm_eq_abs (G i j k)] at h
  exact h

end TwoMarked.QuarticGap

#print axioms TwoMarked.QuarticGap.integral_pair_bound

