import ClassBoundMetric

/-!
# Discriminant normalization of the Gram matrix

The lattice is a full ideal I with I² = (δ). At each embedding put
weight |φδ|⁻¹ on its coordinate. The determinant of the embedding
matrix squared in absolute value is D (N I)². The weights divide
this by |N δ|, exactly canceling the norm of the ideal.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type*} [Field K] [NumberField K]


open scoped ComplexConjugate Real

variable {hK : finrank ℚ K = 3} {L : Set K} {m : ℚ} {v : Fin 3 → K}

lemma ref_discr (hK : finrank ℚ K = 3) :
    Algebra.discr ℚ (bq hK) = (discr K:ℚ) := by
  rw [bq,Basis.coe_reindex,Algebra.discr_reindex,coe_discr]

lemma det_square (h : Candidate hK L m v) :
    ‖(Algebra.embeddingsMatrixReindex ℚ ℂ v (embs hK)).det‖ ^ 2 = m^2 * D K := by
  rw [← norm_pow, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
    basis_change (bq hK), ref_discr, map_mul,map_pow,norm_mul,norm_pow]
  simp only [eq_ratCast,Complex.norm_ratCast, Rat.cast_intCast, ← Rat.cast_abs, h.volume,D]
  simp

def G (δ : K) (v : Fin 3 → K) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => P δ (v i) (v j)

private def diag (hK : finrank ℚ K = 3) (δ : K) : Fin 3 → ℂ :=
  fun i => (‖embs hK i δ‖:ℂ)⁻¹

private lemma gram_matrix (hK : finrank ℚ K = 3) (δ : K) (v : Fin 3 → K) :
    Complex.ofRealHom.mapMatrix (G δ v) =
      let M := Algebra.embeddingsMatrixReindex ℚ ℂ v (embs hK)
      M * Matrix.diagonal (diag hK δ) * M.conjTranspose := by
  dsimp only
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,G,Matrix.of_apply,Complex.ofRealHom_eq_coe,
    gram_real,gram,Matrix.mul_apply,← Equiv.sum_comp (embs hK)]
  apply sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  change embs hK k (v i) * conj (embs hK k (v j)) / (‖embs hK k δ‖:ℂ) =
    embs hK k (v i) * (‖embs hK k δ‖:ℂ)⁻¹ * conj (embs hK k (v j))
  rw [div_eq_mul_inv,mul_right_comm]

private lemma prod_norm (hK : finrank ℚ K = 3) (δ : K) :
    (∏ i, diag hK δ i) = ((|Algebra.norm ℚ δ|:ℚ):ℂ)⁻¹ := by
  have he : (∏ i, ‖embs hK i δ‖) = ((|Algebra.norm ℚ δ|:ℚ):ℝ) := by
    rw [← norm_prod, Equiv.prod_comp (embs hK) (fun φ => φ δ),
      ← Algebra.norm_eq_prod_embeddings,eq_ratCast,Complex.norm_ratCast,Rat.cast_abs]
  rw [show (∏ i,diag hK δ i) = (∏ i, (‖embs hK i δ‖:ℂ))⁻¹ by
    rw [← Finset.prod_inv_distrib]; rfl, ← Complex.ofReal_prod, he, Complex.ofReal_ratCast]

lemma gram_det (h : Candidate hK L m v) (hm : 0 < m) (δ : K)
    (hd : |Algebra.norm ℚ δ| = m^2) :
    (G δ v).det = D K := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (G δ v).det = _
  rw [RingHom.map_det,gram_matrix hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_conjTranspose,prod_norm, hd, mul_right_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, det_square h]
  push_cast
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma one_le_Q {δ x : K} (hδ : δ ≠ 0) (hx : x ≠ 0)
    (hi : IsIntegral ℤ (x*x/δ)) : 1 ≤ Q δ x := by
  have hh : 1 ≤ house (x*x/δ) :=
    one_le_house_of_isIntegral hi (div_ne_zero (mul_ne_zero hx hx) hδ)
  apply hh.trans
  apply (pi_norm_le_iff_of_nonneg (Q_nonneg _ _)).mpr
  intro φ
  let ψ := RingHom.equivRatAlgHom K ℂ φ
  change ‖ψ (x*x/δ)‖ ≤ _
  rw [radius_mul,← sq]
  exact radius_sq_le _ _ _

end TwoMarked.ClassBound.Reduce
