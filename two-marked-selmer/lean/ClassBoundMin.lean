import ClassBoundDet

/-!
# Ternary lattice reduction by elementary shears

A candidate is a triple spanning the required integral lattice and
preserving its determinant. Minimize the product of the three squared
lengths and then sort the resulting basis. Only finitely many vectors
can enter a strictly improving move. No global reduction theorem or
choice of fundamental domain is needed.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type*} [Field K] [NumberField K]

variable {hK : finrank ℚ K = 3} {L : Set K} {m : ℚ}

structure Candidate (hK : finrank ℚ K = 3) (L : Set K) (m : ℚ)
    (v : Fin 3 → K) : Prop where
  spans : (Submodule.span ℤ (Set.range v) : Set K) = L
  volume : |(bq hK).det v| = m

variable {v : Fin 3 → K}

lemma Candidate.mem (h : Candidate hK L m v) (i : Fin 3) : v i ∈ L := by
  rw [← h.spans]
  exact Submodule.subset_span (Set.mem_range_self i)

lemma Candidate.det_ne (h : Candidate hK L m v) (hm : 0 < m) :
    (bq hK).det v ≠ 0 := abs_pos.mp (h.volume.symm ▸ hm)

lemma Candidate.ne (h : Candidate hK L m v) (hm : 0 < m) (i : Fin 3) : v i ≠ 0 :=
  fun hi => h.det_ne hm ((bq hK).det.map_coord_zero i hi)

lemma Candidate.basis (h : Candidate hK L m v) (hm : 0 < m) :
    ∃ b : Basis (Fin 3) ℚ K, (⇑b) = v := by
  have hi := (bq hK).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (h.det_ne hm))
  exact ⟨Basis.mk hi.1 hi.2.ge, Basis.coe_mk _ _⟩

lemma Candidate.permute (h : Candidate hK L m v) (σ : Equiv.Perm (Fin 3)) :
    Candidate hK L m (v ∘ σ) := by
  refine ⟨by rw [σ.surjective.range_comp, h.spans], ?_⟩
  rw [AlternatingMap.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu|hu <;> simp [hu,h.volume]

private def shear (v : Fin 3 → K) (a b : ℤ) : Fin 3 → K :=
  Function.update v 2 (v 2 + a • v 0 + b • v 1)

omit [NumberField K] in
private lemma shear_le (v : Fin 3 → K) (a b : ℤ) :
    Submodule.span ℤ (Set.range (shear v a b)) ≤ Submodule.span ℤ (Set.range v) := by
  let S := Submodule.span ℤ (Set.range v)
  have hw (i : Fin 3) : v i ∈ S := Submodule.subset_span (Set.mem_range_self _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = 2
  · subst i
    rw [shear, Function.update_self]
    exact S.add_mem (S.add_mem (hw _) (S.smul_mem a (hw _))) (S.smul_mem b (hw _))
  rw [shear, Function.update_of_ne hi]
  exact hw i

omit [NumberField K] in
private lemma shear_eq (v : Fin 3 → K) (a b : ℤ) :
    Submodule.span ℤ (Set.range (shear v a b)) = Submodule.span ℤ (Set.range v) := by
  have he : shear (shear v a b) (-a) (-b) = v := by
    ext i
    fin_cases i <;> simp [shear]
    abel
  apply le_antisymm (shear_le _ _ _)
  simpa only [he] using shear_le (shear v a b) (-a) (-b)

private lemma Candidate.shear (h : Candidate hK L m v) (a b : ℤ) :
    Candidate hK L m (shear v a b) := by
  refine ⟨by rw [shear_eq,h.spans], ?_⟩
  let f := (bq hK).det.toMultilinearMap.toLinearMap v 2
  have h₀ : f (v 0) = 0 := (bq hK).det.map_eq_zero_of_eq
    (Function.update v 2 (v 0)) (i:=0) (j:=2) (by simp) (by decide)
  have h₁ : f (v 1) = 0 := (bq hK).det.map_eq_zero_of_eq
    (Function.update v 2 (v 1)) (i:=1) (j:=2) (by simp) (by decide)
  have h₂ : f (v 2) = (bq hK).det v := by
    change (bq hK).det (Function.update v 2 (v 2)) = _
    rw [Function.update_eq_self]
  change |f (v 2 + a • v 0 + b • v 1)| = _
  rw [map_add,map_add,map_zsmul,map_zsmul,h₀,h₁,h₂,smul_zero,smul_zero,add_zero,
    add_zero,h.volume]

def cost (Q : K → ℝ) (v : Fin 3 → K) : ℝ := ∏ i, Q (v i)

structure Smallest (hK : finrank ℚ K = 3) (L : Set K) (m : ℚ) (Q : K → ℝ)
    (v : Fin 3 → K) : Prop extends Candidate hK L m v where
  optimal : ∀ w, Candidate hK L m w → cost Q v ≤ cost Q w

variable {Q : K → ℝ}

lemma Smallest.permute (h : Smallest hK L m Q v) (σ : Equiv.Perm (Fin 3)) :
    Smallest hK L m Q (v ∘ σ) := by
  refine ⟨h.toCandidate.permute σ, ?_⟩
  intro w hw
  have he : cost Q (v ∘ σ) = cost Q v := Equiv.prod_comp σ (fun i => Q (v i))
  exact he.trans_le (h.optimal w hw)

lemma smallest (hm : 0 < m) (init : ∃ v, Candidate hK L m v)
    (hQ : ∀ x ∈ L, x ≠ 0 → 1 ≤ Q x)
    (hfin : ∀ t, {x | x ∈ L ∧ Q x ≤ t}.Finite) :
    ∃ v, Smallest hK L m Q v ∧ Monotone (Q ∘ v) := by
  obtain ⟨u,hu⟩ := init
  let S := {v | Candidate hK L m v ∧ cost Q v ≤ cost Q u}
  have hf : S.Finite := by
    apply (Set.Finite.pi' (t := fun _ : Fin 3 => {x | x ∈ L ∧ Q x ≤ cost Q u})
      (fun _ => hfin _)).subset
    rintro w ⟨hw,hc⟩ i
    have he (j : Fin 3) : 1 ≤ Q (w j) := hQ _ (hw.mem j) (hw.ne hm j)
    refine ⟨hw.mem i,le_trans ?_ hc⟩
    rw [cost,Fin.prod_univ_three]
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have h₃ := one_le_mul_of_one_le_of_one_le h₀ h₁
    have h₄ := le_mul_of_one_le_right (zero_le_one.trans h₃) h₂
    fin_cases i
    · exact (le_mul_of_one_le_right (zero_le_one.trans h₀) h₁).trans h₄
    · exact (le_mul_of_one_le_left (zero_le_one.trans h₁) h₀).trans h₄
    · exact le_mul_of_one_le_left (zero_le_one.trans h₂) h₃
  obtain ⟨v,hv,h⟩ := exists_min_image hf.toFinset (cost Q)
    ⟨u,hf.mem_toFinset.mpr ⟨hu,le_rfl⟩⟩
  obtain ⟨hv,hc⟩ := hf.mem_toFinset.mp hv
  have hh : Smallest hK L m Q v := by
    refine ⟨hv,fun w hw => ?_⟩
    rcases le_total (cost Q w) (cost Q u) with hw'|hw'
    · exact h w (hf.mem_toFinset.mpr ⟨hw,hw'⟩)
    exact hc.trans hw'
  exact ⟨_,hh.permute (Tuple.sort (Q ∘ v)),Tuple.monotone_sort (Q ∘ v)⟩

lemma Smallest.improve (h : Smallest hK L m Q v) (hm : 0 < m)
    (hQ : ∀ x ∈ L, x ≠ 0 → 1 ≤ Q x) (a b : ℤ) :
    Q (v 2) ≤ Q (v 2 + a • v 0 + b • v 1) := by
  have hpos (i : Fin 3) : 0 < Q (v i) := zero_lt_one.trans_le
    (hQ _ (h.toCandidate.mem i) (h.toCandidate.ne hm i))
  have hi := h.optimal _ (h.toCandidate.shear a b)
  rw [cost,cost,Fin.prod_univ_three,Fin.prod_univ_three] at hi
  apply le_of_mul_le_mul_left _ (mul_pos (hpos 0) (hpos 1))
  simpa [shear] using hi

end TwoMarked.ClassBound.Reduce
