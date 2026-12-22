import FieldTailClasses
import ClassBoundDet

/-!
# Two integral coordinates on a cubic order modulo the rational line

Take two integral basis vectors u,v such that 1,u,v are independent.
Signed determinants [1,v,z] and [1,u,z] are integral when z is integral
and jointly have kernel ℚ. The index of 1,u,v need not equal one.
-/

noncomputable section
open NumberField Module TwoMarked.ClassBound
open scoped Classical Real
namespace TwoMarked.FieldTail

variable {K : Type} [Field K] [NumberField K]

lemma qidx_swap (hK : finrank ℚ K = 3) (u v : K) :
    qidx hK v u = -qidx hK u v := by
  rw [qidx_apply,qidx_apply]
  have e : (![1,u,v] : Fin 3 → K) ∘ Equiv.swap 1 2 = ![1,v,u] := by
    ext i
    fin_cases i <;> rfl
  rw [←e]
  exact (bq hK).det.map_swap _ (by decide)

lemma qidx_choice (hK : finrank ℚ K = 3) (b : Basis (Fin 3) ℚ K) :
    ∃ i j, qidx hK (b i) (b j) ≠ 0 ∧ house (b i) ≤ house (b j) := by
  suffices ∃ i j, qidx hK (b i) (b j) ≠ 0 by
    obtain ⟨i,j,h⟩ := this
    rcases le_total (house (b i)) (house (b j)) with h'|h'
    · exact ⟨i,j,h,h'⟩
    · exact ⟨j,i,by rw [qidx_swap]; exact neg_ne_zero.mpr h,h'⟩
  by_contra! h
  have hz (i j : Fin 3) : b.det ![1,b i,b j] = 0 := by
    by_contra hn
    have g := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)
    apply ((bq hK).is_basis_iff_det.mp g).ne_zero
    rw [← qidx_apply, h]
  have x := hz 1 2
  have y := hz 2 0
  have z := hz 0 1
  simp [Basis.det_apply,Matrix.det_fin_three,Basis.toMatrix_apply,Basis.repr_self] at x y z
  have he := b.sum_repr 1
  rw [Fin.sum_univ_three,x,y,z] at he
  simp at he

lemma qidx_bound (hK : finrank ℚ K = 3) (w z : K) :
    |(qidx hK w z:ℝ)| * √(D K) ≤ 6 * house w * house z := by
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ ![1,w,z] (embs hK)
  have hm : M.det^2 = (qidx hK w z : ℂ)^2 * (discr K : ℂ) := by
    unfold M
    rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      basis_change (bq hK), ← qidx_apply,bq,Basis.coe_reindex,
      Algebra.discr_reindex, ← coe_discr]
    simp
  have hh : ‖M.det‖^2 = (|(qidx hK w z:ℝ)| * √(D K))^2 := by
    have hd : 0 ≤ D K := zero_le_one.trans (one_le_D K)
    rw [← norm_pow,hm,norm_mul,norm_pow,Complex.norm_ratCast,
      Complex.norm_intCast,mul_pow,Real.sq_sqrt hd]
    simp [D]
  rw [← (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide)).mp hh]
  have hf (i j : Fin 3) : M i j = embs hK j ((![1,w,z] : Fin 3 → K) i) := rfl
  rw [Matrix.det_fin_three]
  simp only [hf,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_one,one_mul]
  exact complex_det (fun i => embs hK i w) (fun i => embs hK i z) _ _
    (fun i => norm_embedding_le_house _ (embs hK i).toRingHom)
    (fun i => norm_embedding_le_house _ (embs hK i).toRingHom)

lemma qidx_ker (hK : finrank ℚ K = 3) {u v : K} (h : qidx hK u v ≠ 0) (z : K) :
    (qidx hK v z = 0 ∧ qidx hK u z = 0) ↔ ∃ q : ℚ, z = q • (1:K) := by
  have h₁ (w) : qidx hK w 1 = 0 := by
    rw [qidx_apply]
    exact (bq hK).det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have h₂ (w) : qidx hK w w = 0 := by
    rw [qidx_apply]
    exact (bq hK).det.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  constructor
  · intro hz
    have hv : (bq hK).det ![1,u,v] ≠ 0 := by rwa [← qidx_apply]
    obtain ⟨hli,hspan⟩ := (bq hK).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hv)
    let b := Basis.mk hli hspan.ge
    have he : ∃ a b c : ℚ, z = a • (1:K) + b • u + c • v := by
      refine ⟨b.repr z 0,b.repr z 1,b.repr z 2,?_⟩
      have e := b.sum_repr z
      rw [Fin.sum_univ_three] at e
      simp only [b,Basis.coe_mk] at e
      exact e.symm
    obtain ⟨a,r,s,rfl⟩ := he
    simp only [map_add,map_smul,h₁,h₂,smul_eq_mul,mul_zero,zero_add,add_zero] at hz
    have hr := (mul_eq_zero.mp hz.1).resolve_right (by rw [qidx_swap]; exact neg_ne_zero.mpr h)
    have hs := (mul_eq_zero.mp hz.2).resolve_right h
    exact ⟨a,by simp [hr,hs]⟩
  · rintro ⟨q,rfl⟩
    simp only [map_smul,h₁,smul_zero,and_self]

def projection (hK : finrank ℚ K = 3) {u v : K} (h : qidx hK u v ≠ 0)
    (δ : K) (hδ : δ ≠ 0) : Projection K := by
  refine ⟨((qidx hK v).prod (qidx hK u)).comp (LinearMap.mulRight ℚ δ⁻¹),δ,hδ,?_⟩
  intro x
  change (qidx hK v (x*δ⁻¹),qidx hK u (x*δ⁻¹)) = (0,0) ↔ _
  rw [Prod.mk.injEq,← div_eq_mul_inv,qidx_ker hK h]
  exact exists_congr fun q => by rw [div_eq_iff hδ,smul_mul_assoc,one_mul]

lemma projection_apply (hK : finrank ℚ K = 3) {u v : K} (h : qidx hK u v ≠ 0)
    (δ : K) (hδ : δ ≠ 0) (x : K) :
    (projection hK h δ hδ).p x = (qidx hK v (x/δ), qidx hK u (x/δ)) := by
  rw [div_eq_mul_inv]
  rfl

lemma pair_upper (b : Basis (Fin 3) ℚ K) (hl : ∀ i, 1 ≤ house (b i))
    {i j : Fin 3} (hij : i ≠ j) :
    house (b i) * house (b j) ≤ house (b 0) * house (b 1) * house (b 2) := by
  have h (i j l : Fin 3) : house (b i) * house (b j) ≤ house (b i) * house (b j) * house (b l) :=
    le_mul_of_one_le_right (mul_nonneg (house_nonneg _) (house_nonneg _)) (hl l)
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h 0 1 2
  · exact (h 0 2 1).trans (mul_right_comm _ _ _).le
  · rw [mul_comm]
    exact h 0 1 2
  · exact (h 1 2 0).trans (by ring_nf; exact le_rfl)
  · rw [mul_comm]
    exact (h 0 2 1).trans (mul_right_comm _ _ _).le
  · rw [mul_comm]
    exact (h 1 2 0).trans (by ring_nf; exact le_rfl)

lemma proj_bound (hK : finrank ℚ K = 3) {u v : K} (h : house u * house v ≤ 4 * √(D K))
    (hu : 1 ≤ house u) (x : K) :
    |(qidx hK v x:ℝ)| ≤ 144 * house x / (6 * house u) := by
  have hp := zero_lt_one.trans_le hu
  have hd := Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_D K))
  have hx := house_nonneg x
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = |(qidx hK v x:ℝ)| * √(D K) * (6 * house u) := by ring
    _ ≤ 6 * house v * house x * (6*house u) :=
      mul_le_mul_of_nonneg_right (qidx_bound hK v x) (by positivity)
    _ = 36 * (house u * house v) * house x := by ring
    _ ≤ 36 * (4 * √(D K)) * house x := by gcongr
    _ = _ := by ring

theorem order_projection (hK : Module.finrank ℚ K = 3) (b : Module.Basis (Fin 3) ℚ K)
    (hi : ∀ i, IsIntegral ℤ (b i)) (hl : ∀ i, 1 ≤ house (b i))
    (hs : house (b 0) * house (b 1) * house (b 2) ≤ 4 * √(D K))
    (δ : K) (hδ : δ ≠ 0) :
    ∃ (a b : ℝ) (p : Projection K), 1 ≤ a ∧ a ≤ b ∧ √(D K) ≤ a*b ∧ a*b ≤ 144*√(D K) ∧
      (∃ x, (p.p x).2 ≠ 0) ∧ (∀ x, IsIntegral ℤ (x/δ) → ∃ m n : ℤ, p.p x = ((m:ℚ),(n:ℚ))) ∧
      (∀ x, |((p.p x).1 : ℝ)| ≤ 144 * house (x/δ) / a ∧
        |((p.p x).2 : ℝ)| ≤ 144 * house (x/δ) / b) := by
  obtain ⟨i,j,h,hij⟩ := qidx_choice hK b
  have hne : i ≠ j := by
    rintro rfl
    apply h
    rw [qidx_apply]
    exact (bq hK).det.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  have hsmall := (pair_upper b hl hne).trans hs
  let β (l : Fin 3) : 𝓞 K := ⟨b l,hi l⟩
  refine ⟨6 * house (b i),6 * house (b j),projection hK h δ hδ,
    by linarith [hl i],by gcongr,?_,?_,?_,?_,?_⟩
  · have hn : idx hK (β i) (β j) ≠ 0 := by
      intro he
      apply h
      exact (qidx_cast hK (β i) (β j)).trans (by rw [he,Int.cast_zero])
    have he : 1 ≤ |(idx hK (β i) (β j):ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hl' : √(D K) ≤ 6 * house (b i) * house (b j) := by
      exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) he).trans (idx_bound hK _ _)
    linarith [Real.sqrt_nonneg (D K)]
  · linarith
  · exact ⟨b j*δ, by rw [projection_apply,mul_div_cancel_right₀ _ hδ]; exact h⟩
  · intro x hx
    let y : 𝓞 K := ⟨x/δ,hx⟩
    rw [projection_apply]
    exact ⟨_,_,Prod.ext (qidx_cast hK (β j) y) (qidx_cast hK (β i) y)⟩
  · intro x
    rw [projection_apply]
    exact ⟨proj_bound hK hsmall (hl i) _,proj_bound hK
      ((mul_comm _ _).le.trans hsmall) (hl j) _⟩

end TwoMarked.FieldTail

#print axioms TwoMarked.FieldTail.order_projection
