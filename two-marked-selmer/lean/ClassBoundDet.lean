import ClassBoundGenerator

/-!
# Determinants on the trace-zero lattice

Use integral coordinates of 1,w,z for a signed integer determinant. In
absolute value it is the determinant of their three complex embeddings
divided by √D. On trace-zero elements its fibers are affine lines parallel
to w. In particular every nonzero trace-zero w has house ≫ D^(1/6).
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]

/-- All nonzero trace-zero elements in a cubic field are primitive. -/
lemma primitive (hK : finrank ℚ K = 3) {w : K} (hw : w ≠ 0)
    (ht : Algebra.trace ℚ K w = 0) : Algebra.adjoin ℚ ({w} : Set K) = ⊤ := by
  let _ := Subalgebra.isSimpleOrder_of_finrank_prime ℚ K (hK.symm ▸ Nat.prime_three)
  rcases eq_bot_or_eq_top (Algebra.adjoin ℚ ({w} : Set K)) with h|h
  · have hm : w ∈ (⊥ : Subalgebra ℚ K) :=
      h ▸ Algebra.subset_adjoin (Set.mem_singleton w)
    obtain ⟨q,hq⟩ := Algebra.mem_bot.mp hm
    rw [← hq, Algebra.trace_algebraMap, hK, nsmul_eq_mul] at ht
    have : q = 0 := by norm_num at ht; exact ht
    exact (hw (by rw [← hq,this,map_zero])).elim
  exact h

lemma exists_power_basis (hK : finrank ℚ K = 3) {w : K} (hw : w ≠ 0)
    (ht : Algebra.trace ℚ K w = 0) :
    ∃ b : Basis (Fin 3) ℚ K, (⇑b) = ![1,w,w^2] := by
  let e := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral w) (primitive hK hw ht)
  have hd : e.dim = 3 := e.finrank.symm.trans hK
  have hg : e.gen = w := PowerBasis.ofAdjoinEqTop_gen _ _
  refine ⟨e.basis.reindex (finCongr hd), ?_⟩
  ext i
  simp only [Basis.coe_reindex, Function.comp_apply, e.basis_eq_pow, hg,
    finCongr_symm, finCongr_apply, Fin.val_cast]
  fin_cases i <;> simp

def three (hK : finrank ℚ K = 3) :
    Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
  Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
    hK, Fintype.card_fin])

def idx (hK : finrank ℚ K = 3) (w z : 𝓞 K) : ℤ :=
  ((RingOfIntegers.basis K).reindex (three hK)).det ![1,w,z]

def bq (hK : finrank ℚ K = 3) : Basis (Fin 3) ℚ K :=
  (integralBasis K).reindex (three hK)

def qidx (hK : finrank ℚ K = 3) (w : K) : K →ₗ[ℚ] ℚ :=
  (bq hK).det.toMultilinearMap.toLinearMap ![1,w,0] 2

lemma qidx_apply (hK : finrank ℚ K = 3) (w z : K) :
    qidx hK w z = (bq hK).det ![1,w,z] := by
  have h : Function.update (![1,w,0] : Fin 3 → K) (2:Fin 3) z = ![1,w,z] := by
    ext i; fin_cases i <;> simp
  change (bq hK).det (Function.update _ (2:Fin 3) z) = _
  rw [h]

lemma qidx_cast (hK : finrank ℚ K = 3) (w z : 𝓞 K) :
    qidx hK (w:K) (z:K) = (idx hK w z : ℚ) := by
  rw [qidx_apply, idx, Basis.det_apply, Basis.det_apply]
  change _ = algebraMap ℤ ℚ _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  have he : (![1,(w:K),(z:K)] : Fin 3 → K) j =
      algebraMap (𝓞 K) K ((![1,w,z] : Fin 3 → 𝓞 K) j) := by
    fin_cases j <;> simp
  rw [Matrix.map_apply, bq, Basis.toMatrix_apply, Basis.toMatrix_apply, he,
    Basis.repr_reindex_apply, Basis.repr_reindex_apply, integralBasis_repr_apply]

lemma basis_change (b : Basis (Fin 3) ℚ K) (v : Fin 3 → K) :
    Algebra.discr ℚ v = (b.det v)^2 * Algebra.discr ℚ b := by
  rw [Basis.det_apply, ← Algebra.discr_of_matrix_vecMul]
  congr 1
  ext i
  rw [Matrix.vecMul, dotProduct]
  simp only [Matrix.map_apply, Basis.toMatrix_apply]
  exact (b.sum_repr (v i)).symm.trans (sum_congr rfl fun j _ => by
    rw [Algebra.smul_def, mul_comm])

def embs (hK : finrank ℚ K = 3) : Fin 3 ≃ (K →ₐ[ℚ] ℂ) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, hK])

lemma det_formula (hK : finrank ℚ K = 3) (w z : 𝓞 K) :
    (Algebra.embeddingsMatrixReindex ℚ ℂ ![1,(w:K),(z:K)] (embs hK)).det ^ 2 =
      (idx hK w z : ℂ)^2 * (discr K : ℂ) := by
  rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      basis_change (bq hK), ← qidx_apply, qidx_cast, bq, Basis.coe_reindex,
      Algebra.discr_reindex, ← coe_discr]
  simp


private theorem qidx_nonzero (hK : finrank ℚ K = 3) {w : K}
    (hw : w ≠ 0) (ht : Algebra.trace ℚ K w = 0) : qidx hK w (w^2) ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_power_basis hK hw ht
  rw [qidx_apply, ← hb]
  exact ((bq hK).is_basis_iff_det.mp
    (by exact ⟨b.linearIndependent, b.span_eq⟩)).ne_zero

private theorem qidx_line (hK : finrank ℚ K = 3) {w z : K}
    (hw : w ≠ 0) (ht : Algebra.trace ℚ K w = 0) (hz : Algebra.trace ℚ K z = 0)
    (hd : qidx hK w z = 0) : ∃ q : ℚ, z = q • w := by
  obtain ⟨b,hb⟩ := exists_power_basis hK hw ht
  have hp : ∃ a q c : ℚ, a • (1:K) + q • w + c • (w^2) = z := by
    refine ⟨b.repr z 0,b.repr z 1,b.repr z 2,?_⟩
    have he := b.sum_repr z
    rw [hb, Fin.sum_univ_three] at he
    exact he
  obtain ⟨a,q,c,rfl⟩ := hp
  have h₁ : qidx hK w 1 = 0 := by
    rw [qidx_apply]
    exact (bq hK).det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have h₂ : qidx hK w w = 0 := by
    rw [qidx_apply]
    exact (bq hK).det.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  simp only [map_add, map_smul, h₁, h₂, mul_zero, zero_add, smul_eq_mul] at hd
  have hc := (mul_eq_zero.mp hd).resolve_right (qidx_nonzero hK hw ht)
  have h₃ : Algebra.trace ℚ K 1 = 3 := by
    simpa [hK] using Algebra.trace_algebraMap (S := K) (1:ℚ)
  rw [hc,zero_smul,add_zero,map_add,map_smul,map_smul,h₃,ht,smul_zero,add_zero,smul_eq_mul] at hz
  replace hz := (mul_eq_zero.mp hz).resolve_right (by norm_num)
  exact ⟨q,by simp [hc,hz]⟩

lemma trace_coe_zero {w : 𝓞 K} (h : Algebra.trace ℤ (𝓞 K) w = 0) :
    Algebra.trace ℚ K (w:K) = 0 := by
  rw [← Algebra.coe_trace_int, h, Int.cast_zero]

lemma idx_line (hK : finrank ℚ K = 3) {w z y : 𝓞 K}
    (hw : w ≠ 0) (ht : Algebra.trace ℤ (𝓞 K) w = 0)
    (hz : Algebra.trace ℤ (𝓞 K) z = 0) (hy : Algebra.trace ℤ (𝓞 K) y = 0)
    (hd : idx hK w z = idx hK w y) : ∃ q : ℚ, (z:K) - y = q • (w:K) := by
  apply qidx_line hK (show (w:K) ≠ 0 from Subtype.coe_ne_coe.mpr hw) (trace_coe_zero ht)
  · rw [map_sub,trace_coe_zero hz,trace_coe_zero hy,sub_zero]
  rw [map_sub,qidx_cast hK w z,qidx_cast hK w y,hd,sub_self]

lemma idx_nonzero (hK : finrank ℚ K = 3) {w : 𝓞 K} (hw : w ≠ 0)
    (ht : Algebra.trace ℤ (𝓞 K) w = 0) : idx hK w (w^2) ≠ 0 := by
  intro he
  apply qidx_nonzero hK (show (w:K) ≠ 0 from Subtype.coe_ne_coe.mpr hw) (trace_coe_zero ht)
  have hh := qidx_cast hK w (w^2)
  change qidx hK _ (algebraMap (𝓞 K) K (w^2)) = _ at hh
  rw [map_pow,he,Int.cast_zero] at hh
  exact hh

lemma complex_det (x y : Fin 3 → ℂ) (A B : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ A) (hy : ∀ i, ‖y i‖ ≤ B) :
    ‖x 1 * y 2 - x 2 * y 1 - x 0 * y 2 + x 2 * y 0 + x 0 * y 1 - x 1 * y 0‖ ≤ 6*A*B := by
  have hb (i j : Fin 3) : ‖x i * y j‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul (hx _) (hy _) (norm_nonneg _) ((norm_nonneg _).trans (hx 0))
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add ((norm_add_le _ _).trans
       (add_le_add ((norm_add_le _ _).trans
         (add_le_add ((norm_sub_le _ _).trans
           (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb 1 2) (hb 2 1))) (hb 0 2)))
           (hb 2 0))) (hb 0 1))) (hb 1 0)
    _ = 6*A*B := by ring

theorem idx_bound (hK : finrank ℚ K = 3) (w z : 𝓞 K) :
    |(idx hK w z:ℝ)| * Real.sqrt (D K) ≤ 6 * house (w:K) * house (z:K) := by
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ ![1,(w:K),(z:K)] (embs hK)
  have hh : ‖M.det‖^2 = (|(idx hK w z:ℝ)| * Real.sqrt (D K))^2 := by
    have hd : 0 ≤ D K := le_trans zero_le_one (one_le_D K)
    rw [← norm_pow, show M.det ^ 2 = _ from det_formula hK w z,
        norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_intCast, mul_pow,
        Real.sq_sqrt hd]
    simp [D]
  rw [← (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide)).mp hh]
  have hf (i j : Fin 3) : M i j = embs hK j ((![1,(w:K),(z:K)] : Fin 3 → K) i) := rfl
  rw [Matrix.det_fin_three]
  simp only [hf,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_one,one_mul]
  exact complex_det (fun i => embs hK i (w:K)) (fun i => embs hK i (z:K)) _ _
    (fun i => norm_embedding_le_house _ (embs hK i).toRingHom)
    (fun i => norm_embedding_le_house _ (embs hK i).toRingHom)

theorem house_lower (hK : finrank ℚ K = 3) {w : 𝓞 K} (hw : w ≠ 0)
    (ht : Algebra.trace ℤ (𝓞 K) w = 0) :
    Real.sqrt (D K) ≤ 6 * house (w:K) ^ 3 := by
  have hi : 1 ≤ |(idx hK w (w^2):ℝ)| := by
    exact_mod_cast Int.one_le_abs (idx_nonzero hK hw ht)
  calc
    _ ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hi
    _ ≤ _ := idx_bound hK _ _
    _ = _ := by
      have h : ((w^2:𝓞 K):K) = (w:K)^2 := map_pow (algebraMap (𝓞 K) K) w 2
      rw [h,house_pow]; ring

end TwoMarked.ClassBound
