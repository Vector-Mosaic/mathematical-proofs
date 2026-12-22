import RealCountBounded
import RealCountTensor
import DistinguishedCode
import CovolumeNormalize

/-! # Reducing integral tensors to weighted boxes -/
open Matrix Finset
noncomputable section
namespace TwoMarked.RealCount

open Orbit Distinguished Covolume

lemma reduce_signed {g : Plane} (hg : |g.det| = 1) :
    ∃ v : Col, ∃ n : ℕ, Reduced g v ((2:ℝ)^n) 3 := by
  let J : Plane := !![1,0;0,g.det]
  have hJ : J.det = g.det := by simp [J, det_fin_two]
  have ht : (g * J).det = 1 := by
    rw [Matrix.det_mul,hJ,← pow_two,← sq_abs,hg,one_pow]
  obtain ⟨v,n,h⟩ := plane_reduction ht
  refine ⟨v,n,?_⟩
  intro i j
  have h' := h i j
  rw [← Matrix.mul_assoc] at h'
  fin_cases j <;> simpa [Matrix.mul_apply,J,Fin.sum_univ_two,abs_mul,hg] using h'

lemma packet_abs (p : Packet) (i : Fin 4) : |((packetPoint p).val i).det| = 1 := by
  have h0 : |((packetPoint p).val 0).det| = 1 := packetPoint_abs p 0
  have h1 : |((packetPoint p).val 1).det| = 1 := packetPoint_abs p 1
  have h2 : |((packetPoint p).val 2).det| = 1 := packetPoint_abs p 2
  have h := congrArg abs (packetPoint p).property
  simp only [Orbit.factor,abs_mul,h0,h1,h2,one_mul,abs_one] at h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h

lemma row_estimate {j : Shape} {g : Plane} {v : Col} (s : Index)
    {i : Fin 4} (h : Reduced g v ((2:ℝ)^j i) 3) (r : Fin 2) :
    |(v.mat * g) (bit s i) r| ≤ 3 / (2:ℝ)^j i * slotFactor j s i := by
  have hp : (0:ℝ) < 2^j i := by positivity
  by_cases hs : i ∈ s
  · have a := h 1 r
    rw [Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_two] at a
    simp [Distinguished.gauge,abs_mul,abs_of_pos hp] at a
    simp only [slotFactor,bit,ite_eq_left hs]
    convert (inv_mul_le_iff₀ hp).mp a using 1
    field_simp
  · have a := h 0 r
    rw [Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_two] at a
    simp [Distinguished.gauge,abs_mul,abs_of_pos hp] at a
    simp only [slotFactor,bit,ite_eq_right hs,mul_one]
    rwa [le_div_iff₀ hp,mul_comm]

lemma coefficient_bound {R : ℝ} {Y : Mat ℝ} (hY : ∀ r c, |Y r c| ≤ R)
    {j : Shape} {g : Fin 4 → Plane} {v : Fin 4 → Col}
    (h : ∀ i, Reduced (g i) (v i) ((2:ℝ)^j i) 3) (s : Index) :
    |coef (transform (fun i => (v i).mat * g i) Y) s| ≤ width (1296*R) j s := by
  have hs (t : Index) :
      |(∏ i, ((v i).mat * g i) (bit s i) (bit t i)) * coef Y t| ≤ width (81*R) j s := by
    rw [abs_mul,Finset.abs_prod]
    have hp : (∏ i, |((v i).mat * g i) (bit s i) (bit t i)|) ≤
        ∏ i, 3 / (2:ℝ)^j i * slotFactor j s i := by
      gcongr ∏ i, ?_ with i
      exact row_estimate s (h i) _
    refine (mul_le_mul hp (hY _ _) (abs_nonneg _) ?_).trans_eq ?_
    · exact prod_nonneg (fun i _ => mul_nonneg (by positivity) (slotFactor_pos j s i).le)
    · rw [prod_mul_distrib,prod_slotFactor,prod_div_distrib,prod_const,card_univ,
        Fintype.card_fin,width,D,Nat.cast_prod]
      simp only [Nat.cast_pow,Nat.cast_ofNat]
      ring
  rw [transform_entry]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _c : Fin 4, ∑ _r : Fin 4, width (81*R) j s := by
      apply sum_le_sum
      intro c _
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun r _ => hs (subsetOf r c))
    _ = _ := by simp [width]; ring


def integralRows (v : Fin 4 → Col) : G' ℤ :=
  ⟨fun i => (v i).intMat, by
    have hd (i : Fin 4) : (v i).intMat.det = 1 := by
      simpa [Col.intMat,det_fin_two] using (v i).det
    simp only [Orbit.factor,hd,mul_one]⟩

lemma integralRows_apply (v : Fin 4 → Col) (i : Fin 4) :
    (realCast (integralRows v)).val i = (v i).mat :=
  Matrix.ext ((v i).cast_mat)

lemma integralRows_transform (v : Fin 4 → Col) (p : Packet) (Y : Mat ℝ) :
    realCast (integralRows v) • packetPoint p • Y =
      transform (fun i => (v i).mat * (packetPoint p).val i) Y := by
  rw [← mul_smul,G'.smul_def,G'.val_mul]
  have he : (realCast (integralRows v)).val = fun i => (v i).mat := funext (integralRows_apply v)
  rw [he]
  rfl

theorem HasBoundedRep.reduce {B : Mat ℤ} {R : ℝ} (hb : HasBoundedRep B R) :
    ∃ g : G' ℤ, ∃ j : Shape, ∀ s, |(↑(coef (g • B) s) : ℝ)| ≤ width (1296*R) j s := by
  obtain ⟨u,hu⟩ := hb
  let Y := u • realMat B
  obtain ⟨p,hp⟩ := cover_surjective u⁻¹
  have he : packetPoint p • Y = realMat B := by
    change cover p • (u • realMat B) = _
    rw [hp,inv_smul_smul]
  choose v j h using fun i => reduce_signed (packet_abs p i)
  refine ⟨integralRows v,j,fun s => ?_⟩
  have hw := coefficient_bound (Y := Y) hu h s
  rw [← integralRows_transform,he] at hw
  have hcast : realCast (integralRows v) • realMat B = realMat (integralRows v • B) :=
    (G'.map_smul _ _ _).symm
  rw [hcast] at hw
  exact hw

end TwoMarked.RealCount
