import ObstructionLocal

/-!
# Splitting the projective cocycle

Choose a nonzero column v of the descended singular matrix N and a fixed
matrix M taking v off its line. The columns v and Mv form a basis. Under
twisted Galois action both are multiplied by the same scalar.
-/

noncomputable section
open TwoMarked.Selmer
namespace TwoMarked.Obstruction.Slot

section Linear
variable {F : Type} [Field F]

def columns (j : Fin 2) (X Y : M₂ F) : M₂ F := Matrix.of fun i => ![X i j,Y i j]

lemma columns_det (j : Fin 2) (X Y : M₂ F) :
    (columns j X Y).det = X 0 j * Y 1 j - Y 0 j * X 1 j := by
  rw [Matrix.det_fin_two]; rfl

def minor (j : Fin 2) (N : M₂ F) : M₂ F →ₗ[F] F where
  toFun M := (columns j N (M*N)).det
  map_add' M N' := by
    simp only [columns_det,add_mul,Matrix.add_apply]
    ring
  map_smul' t M := by
    simp [columns_det]
    ring

lemma some_minor (N : M₂ F) {i j : Fin 2} (hne : N i j ≠ 0) :
    ∃ M : M₂ F, minor j N M ≠ 0 := by
  fin_cases i
  · refine ⟨!![0,0;1,0],?_⟩
    simp [minor,columns_det,Matrix.mul_apply,Fin.sum_univ_two]
    exact hne
  · refine ⟨!![0,1;0,0],?_⟩
    simp [minor,columns_det,Matrix.mul_apply,Fin.sum_univ_two]
    exact hne

lemma columns_mul (A X Y : M₂ F) (j : Fin 2) :
    A * columns j X Y = columns j (A*X) (A*Y) := by
  ext i k
  fin_cases k <;> rfl

lemma column_ratio {N : M₂ F} (hd : N.det = 0)
    {i j : Fin 2} (hne : N i j ≠ 0) (A : M₂ F) :
    ∀ k, (N*A) k j = ((N*A) i j / N i j) * N k j := by
  have hminor (k l : Fin 2) : N k l * N i j = N i l * N k j := by
    rw [Matrix.det_fin_two] at hd
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta,Fin.mk_one] at * <;>
      first | ring | linear_combination hd | linear_combination -hd
  intro k
  rw [div_mul_eq_mul_div,eq_div_iff hne,Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  linear_combination A l j * hminor k l

end Linear

theorem basis (s : Slot) {N : M₂ K} (hn : s.Fixed N) (hne : N ≠ 0) (hd : N.det = 0) :
    ∃ B : M₂ K, IsUnit B.det ∧ ∀ σ : G, ∃ d : K, d ≠ 0 ∧
      s.c σ * (auto σ).mapMatrix B = d • B := by
  obtain ⟨i,j,hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨T,ht⟩ := some_minor N hij
  obtain ⟨M,hm,hM⟩ := s.exists_fixed (minor j N) T ht
  let B := columns j N (M*N)
  have hdet : B.det ≠ 0 := hM
  refine ⟨B,isUnit_iff_ne_zero.mpr hdet,fun σ => ?_⟩
  let d := (N*s.c σ) i j / N i j
  have hr (k : Fin 2) : (N*s.c σ) k j = d * N k j := column_ratio hd hij _ k
  have hmr (k : Fin 2) : (M*N*s.c σ) k j = d * (M*N) k j := by
    rw [mul_assoc, Matrix.mul_apply, Matrix.mul_apply (M:=M) (N:=N), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hr]
    ring
  have he : s.c σ * (auto σ).mapMatrix B = d • B := by
    have hB : (auto σ).mapMatrix B =
        columns j ((auto σ).mapMatrix N) ((auto σ).mapMatrix (M*N)) := by
      ext k l
      fin_cases l <;> rfl
    rw [hB,columns_mul, ← hn σ, ← (hm.mul hn) σ]
    ext k l
    fin_cases l
    · exact hr k
    · exact hmr k
  refine ⟨d,?_,he⟩
  intro hz
  rw [hz, zero_smul] at he
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul,← RingHom.map_det,Matrix.det_zero] at he'
  exact mul_ne_zero (s.reg σ).ne_zero ((map_ne_zero (auto σ)).2 hdet) he'

theorem split (s : Slot) (real : s.Splits ℝ)
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, s.Splits ℚ_[p]) :
    ∃ U : M₂ K, IsUnit U.det ∧ ∀ σ : G, ∃ d : K, d ≠ 0 ∧
      U * s.c σ = d • (auto σ).mapMatrix U := by
  obtain ⟨_,hn,hne,hd⟩ := s.singular real padic
  obtain ⟨B,hb,hs⟩ := s.basis hn hne hd
  refine ⟨B⁻¹,?_,fun σ => ?_⟩
  · have h := congrArg Matrix.det (Matrix.nonsing_inv_mul B hb)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_of_mul_isUnit_left (y := B.det) (by rw [h]; exact isUnit_one)
  · obtain ⟨d,hd,he⟩ := hs σ
    refine ⟨d,hd,?_⟩
    apply cancel_right (A := (auto σ).mapMatrix B)
    · rw [← RingHom.map_det]; exact hb.map _
    rw [mul_assoc,he,Matrix.mul_smul,Matrix.smul_mul,
      ← map_mul,Matrix.nonsing_inv_mul B hb,map_one]

end TwoMarked.Obstruction.Slot

#print axioms TwoMarked.Obstruction.Slot.split
