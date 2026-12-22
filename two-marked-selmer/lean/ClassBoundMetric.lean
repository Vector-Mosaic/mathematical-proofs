import ClassBoundMin

/-! # The rescaled embedding metric

The contribution of φ to Q(x) is |φ(x)|²/|φ(δ)|. The associated Hermitian
form is real since embeddings come in conjugate pairs. -/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type*} [Field K] [NumberField K]

open scoped ComplexConjugate Real

abbrev Places (F : Type*) [Field F] [NumberField F] := F →ₐ[ℚ] ℂ

private def involution (K : Type*) [Field K] [NumberField K] : Equiv.Perm (Places K) where
  toFun φ := (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp φ
  invFun φ := (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp φ
  left_inv φ := by ext x; change conj (conj (φ x)) = _; simp
  right_inv φ := by ext x; change conj (conj (φ x)) = _; simp

def gram (δ x y : K) : ℂ := ∑ φ : Places K, φ x * conj (φ y) / (‖φ δ‖:ℂ)
def P (δ x y : K) : ℝ := (gram δ x y).re
def Q (δ x : K) : ℝ := P δ x x
def radius (δ x : K) (φ : Places K) := ‖φ x‖ / √‖φ δ‖
def μ (δ x : K) := ∑ φ : Places K, radius δ x φ

lemma radius_nonneg (δ x : K) (φ : Places K) : 0 ≤ radius δ x φ := by
  unfold radius
  positivity

lemma μ_nonneg (δ x : K) : 0 ≤ μ δ x := sum_nonneg (fun φ _ => radius_nonneg _ _ φ)

lemma radius_le (δ x : K) (φ : Places K) : radius δ x φ ≤ μ δ x :=
  single_le_sum (f := radius δ x) (fun ψ _ => radius_nonneg _ _ ψ) (mem_univ φ)

lemma μ_tri (δ x y : K) : μ δ (x+y) ≤ μ δ x + μ δ y := by
  rw [μ,μ,μ,← sum_add_distrib]
  apply sum_le_sum
  intro φ _
  rw [radius,radius,radius,map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

lemma μ_scale (δ : K) (n : ℕ) (x : K) : μ δ (n • x) ≤ n * μ δ x := by
  rw [μ,μ,Finset.mul_sum]
  apply sum_le_sum
  intro φ _
  rw [radius,radius,map_nsmul,nsmul_eq_mul,norm_mul,Complex.norm_natCast,mul_div_assoc]

lemma gram_real (δ x y : K) : (P δ x y:ℂ) = gram δ x y := by
  apply Complex.conj_eq_iff_re.mp
  unfold gram
  rw [map_sum]
  apply Fintype.sum_equiv (involution K)
  intro φ
  change _ = conj (φ x) * conj (conj (φ y)) / (‖conj (φ δ)‖:ℂ)
  simp only [map_div₀,map_mul,Complex.norm_conj,Complex.conj_ofReal]

lemma symm (δ x y : K) : P δ x y = P δ y x := by
  have hh : conj (gram δ x y) = gram δ y x := by
    rw [gram,gram,map_sum]
    apply sum_congr rfl
    intro φ _
    simp [mul_comm]
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re hh)

lemma P_add (δ x y z : K) : P δ (x+y) z = P δ x z + P δ y z := by
  simp only [P,gram,map_add,add_mul,add_div,sum_add_distrib,Complex.add_re]

lemma P_add' (δ x y z : K) : P δ x (y+z) = P δ x y + P δ x z := by
  rw [symm δ x, P_add, symm δ y, symm δ z]

lemma P_neg (δ x y : K) : P δ (-x) y = -P δ x y := by
  simp only [P,gram,map_neg,neg_mul,neg_div,sum_neg_distrib,Complex.neg_re]

lemma P_neg' (δ x y : K) : P δ x (-y) = -P δ x y := by
  rw [symm δ x, P_neg, symm δ y]

lemma Q_eq (δ x : K) : Q δ x = ∑ φ : Places K, (radius δ x φ)^2 := by
  apply Complex.ofReal_injective
  rw [Q,gram_real,gram,Complex.ofReal_sum]
  apply sum_congr rfl
  intro φ _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,radius,div_pow,
    Real.sq_sqrt (norm_nonneg _), Complex.ofReal_div]

lemma Q_nonneg (δ x : K) : 0 ≤ Q δ x := by
  rw [Q_eq]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

lemma radius_sq_le (δ x : K) (φ : Places K) : (radius δ x φ)^2 ≤ Q δ x := by
  rw [Q_eq]
  exact single_le_sum (f := fun ψ => (radius δ x ψ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ φ)

lemma radius_le_sqrt (δ x : K) (φ : Places K) : radius δ x φ ≤ √(Q δ x) :=
  Real.le_sqrt_of_sq_le (radius_sq_le δ x φ)

lemma μ_le (hK : finrank ℚ K = 3) (δ x : K) : μ δ x ≤ 3 * √(Q δ x) := by
  calc
    _ ≤ ∑ _φ : Places K, √(Q δ x) := sum_le_sum (fun φ _ => radius_le_sqrt _ _ φ)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,AlgHom.card,hK]
      norm_num

lemma radius_mul {δ : K} (x y : K) (φ : Places K) :
    ‖φ (x*y/δ)‖ = radius δ x φ * radius δ y φ := by
  rw [map_div₀,map_mul,norm_div,norm_mul,radius,radius,div_mul_div_comm,
    Real.mul_self_sqrt (norm_nonneg _)]

lemma house_div {δ : K} (x y : K) :
    house (x*y/δ) ≤ μ δ x * μ δ y := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (μ_nonneg _ _) (μ_nonneg _ _))).mpr
  intro φ
  let ψ := RingHom.equivRatAlgHom K ℂ φ
  change ‖ψ (x*y/δ)‖ ≤ _
  rw [radius_mul]
  exact mul_le_mul (radius_le _ _ _) (radius_le _ _ _) (radius_nonneg _ _ _) (μ_nonneg _ _)

lemma compact {δ : K} (hδ : δ ≠ 0) (L : Set K)
    (hi : ∀ x ∈ L, IsIntegral ℤ x) (t : ℝ) : {x | x ∈ L ∧ Q δ x ≤ t}.Finite := by
  apply (Embeddings.finite_of_norm_le K ℂ (√t * √(house δ))).subset
  rintro z ⟨hz,hq⟩
  refine ⟨hi z hz,?_⟩
  intro φ
  let ψ := RingHom.equivRatAlgHom K ℂ φ
  have hp : 0 < √‖ψ δ‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr ((map_ne_zero ψ).mpr hδ))
  have he : radius δ z ψ ≤ √t := (radius_le_sqrt _ _ _).trans (Real.sqrt_le_sqrt hq)
  exact ((div_le_iff₀ hp).mp he).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (norm_embedding_le_house δ φ))
      (Real.sqrt_nonneg _))

end TwoMarked.ClassBound.Reduce
