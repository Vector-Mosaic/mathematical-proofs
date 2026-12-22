import IncidenceDecomposableBasic
import BidegreeAdjugate

/-! # Decomposability imposes a polynomial condition on any three rows -/

namespace TwoMarked.Incidence.Decomposable

open Matrix Finset Bidegree

variable {K : Type} [Field K] [CharZero K]
variable {A : Mat} {j : Fin 4}

omit [CharZero K] in
lemma kernel_cofactor {B : Matrix (Fin 4) (Fin 4) K} {v : Fin 4 → K}
    (hv : ∀ i, ∑ j, B i j * v j = 0) (i j k : Fin 4) :
    v i * B.adjugate k j = B.adjugate i j * v k := by
  let C := B.updateRow j (Pi.single i 1)
  have h : C *ᵥ v = v i • Pi.single j 1 := by
    funext u
    by_cases hj : u = j
    · subst u
      simp [C,mulVec,dotProduct,Pi.single_apply]
    · simp [C,mulVec,dotProduct,hv,hj]
  have he : C.adjugate *ᵥ (C *ᵥ v) = C.det • v := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [h,mulVec_smul,mulVec_single_one] at he
  have h₁ : C.adjugate k j = B.adjugate k j := by
    simp [C,adjugate_apply]
  have h₂ : C.det = B.adjugate i j := (adjugate_apply B i j).symm
  have h₃ := congrFun he k
  change v i * C.adjugate k j = C.det * v k at h₃
  rwa [h₁,h₂] at h₃

lemma quad_eq (h : Decomposable K A) (j : Fin 4) :
    A.adjugate 0 j * A.adjugate 3 j = A.adjugate 1 j * A.adjugate 2 j := by
  obtain ⟨v,hv,hq,h⟩ := h
  let φ := Int.castRingHom K
  let B := φ.mapMatrix A
  have hb : ∀ i, ∑ j, B i j * v j = 0 := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have he : B.adjugate 0 j * B.adjugate 3 j = B.adjugate 1 j * B.adjugate 2 j := by
    apply mul_left_cancel₀ (mul_ne_zero hi hi)
    rw [mul_mul_mul_comm (v i) (v i),mul_mul_mul_comm (v i) (v i)]
    simp only [kernel_cofactor hb i j]
    rw [mul_mul_mul_comm (B.adjugate i j) (v 0),hq]
    ring
  unfold B at he
  rw [←RingHom.map_adjugate] at he
  exact_mod_cast (show ((A.adjugate 0 j:ℤ):K) * (A.adjugate 3 j:ℤ) =
    ((A.adjugate 1 j:ℤ):K) * (A.adjugate 2 j:ℤ) from he)

lemma singular (h : Decomposable K A) : A.det = 0 := by
  obtain ⟨v,hv,_,h⟩ := h
  let φ := Int.castRingHom K
  let B := φ.mapMatrix A
  have hb : B *ᵥ v = 0 := funext h
  have he : B.adjugate *ᵥ (B *ᵥ v) = B.det • v := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [hb,mulVec_zero] at he
  have hd := (smul_eq_zero.mp he.symm).resolve_right hv
  unfold B at hd
  rw [←RingHom.map_det] at hd
  exact_mod_cast (show (A.det:K) = 0 from hd)

lemma normal_of_high (h : Decomposable K A) (ha : ¬ Low A) :
    ∃ n : Normal, Primitive n ∧ (∃ (j : Fin 4) (d : ℤ), d ≠ 0 ∧ ∀ i, A.adjugate i j = d*n i) ∧
      Kills n Aᵀ := by
  obtain ⟨i,j,he⟩ := high_cofactor ha
  obtain ⟨d,n,hd,hn,hg⟩ := primitive_part (fun k => A.adjugate k j) he
  obtain ⟨a,ha⟩ := gcd_eq_sum_mul univ n
  refine ⟨n,⟨a,ha.symm.trans hg⟩,⟨j,d,hd,hn⟩,?_⟩
  intro l
  have hh : (A * A.adjugate) l j = 0 := by rw [mul_adjugate,singular h,zero_smul];rfl
  apply mul_left_cancel₀ hd
  rw [mul_sum,mul_zero,←hh,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [hn,transpose_apply];ring

end TwoMarked.Incidence.Decomposable
