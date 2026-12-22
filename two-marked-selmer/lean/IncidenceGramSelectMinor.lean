import IncidenceGram

/-! # Detecting a nondegenerate principal block with one row minor

For rank exactly two, factor G = BC through a two-dimensional space.
A nonsingular minor in the first two rows of RG gives nonsingular
leading row and column factors of RGRᵀ by symmetry.
-/
noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Incidence.Gram

variable {K : Type} [Field K]

def minor (G : Mat K) (i j k l : Fin 4) := G i k * G j l - G i l * G j k

theorem minor_zero (G : Mat K) (h : G.rank ≤ 1) (i j k l : Fin 4) :
    minor G i j k l = 0 := by
  let T := G.submatrix ![i,j] ![k,l]
  by_contra hn
  have hu : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    exact hn
  have e := (Matrix.rank_submatrix_le G ![i,j] ![k,l]).trans h
  rw [T.rank_of_isUnit hu,Fintype.card_fin] at e
  contradiction

theorem rank_of_zero_minors (G : Mat K) (h : ∀ i j k l, minor G i j k l = 0) :
    G.rank ≤ 1 := by
  by_cases he : ∀ i j, G i j = 0
  · have hz : G = Matrix.vecMulVec 0 (0 : Fin 4 → K) := by ext i j; simp [he]
    rw [hz]
    exact rank_vecMulVec_le ..
  push Not at he
  obtain ⟨i,j,hij⟩ := he
  have hz : G = Matrix.vecMulVec (fun a => G a j) (fun b => G i b / G i j) := by
    ext a b
    rw [vecMulVec_apply,← mul_div_assoc,eq_div_iff hij]
    exact sub_eq_zero.mp (h a i b j)
  rw [hz]
  exact rank_vecMulVec_le ..

lemma factor_two (G : Mat K) (h : G.rank = 2) :
    ∃ (B : Matrix (Fin 4) (Fin 2) K) (C : Matrix (Fin 2) (Fin 4) K), G = B * C := by
  let W := Submodule.span K (Set.range G.col)
  let b := Module.finBasisOfFinrankEq K W ((rank_eq_finrank_span_cols G).symm.trans h)
  let col (i : Fin 4) : W := ⟨G.col i,Submodule.subset_span (Set.mem_range_self _)⟩
  refine ⟨Matrix.of (fun i j => (b j).1 i), Matrix.of (fun i j => b.repr (col j) i),?_⟩
  ext i j
  let f := (LinearMap.proj i).comp W.subtype
  have e := congrArg f (b.sum_repr (col j))
  rw [map_sum] at e
  rw [Matrix.mul_apply]
  exact e.symm.trans (Finset.sum_congr rfl fun a _ => by rw [map_smul]; exact mul_comm _ _)

abbrev first : Fin 2 → Fin 4 := ![0,1]

lemma two_by_two (G : Mat K) (k l : Fin 4) :
    (G.submatrix first ![k,l]).det = minor G 0 1 k l := by
  rw [Matrix.det_fin_two]; rfl

lemma principal (G R : Mat K) (hs : Gᵀ = G) (h : G.rank = 2)
    {k l : Fin 4} (hm : minor (R*G) 0 1 k l ≠ 0) :
    minor (R*G*Rᵀ) 0 1 0 1 ≠ 0 := by
  obtain ⟨B,C,hg⟩ := factor_two G h
  rw [←two_by_two] at hm ⊢
  have he : ((G*Rᵀ).submatrix ![k,l] first).det ≠ 0 := by
    rw [← Matrix.det_transpose,Matrix.transpose_submatrix,Matrix.transpose_mul,
      Matrix.transpose_transpose,hs]
    exact hm
  rw [hg,←Matrix.mul_assoc,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.det_mul] at hm
  rw [hg,Matrix.mul_assoc,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.det_mul] at he
  rw [hg,←Matrix.mul_assoc R B C, Matrix.mul_assoc (R*B) C Rᵀ,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.det_mul]
  exact mul_ne_zero (left_ne_zero_of_mul hm) (right_ne_zero_of_mul he)

end TwoMarked.Incidence.Gram
