import RealCountBox

/-! # Dyadic boxes of coefficient tensors
A coefficient is indexed by the slots in which its row is the second row.
The scale C includes a constant from the bounded representative and row bounds.
-/
open Finset
noncomputable section
namespace TwoMarked.RealCount

abbrev Index := Finset (Fin 4)

theorem card_index : Fintype.card Index = 16 := by
  norm_num [Index, Fintype.card_finset]

def weightFactor (j : Shape) (s : Index) : ℕ := ∏ i ∈ s, (2 ^ j i)^2

theorem factor_pos (j : Shape) (s : Index) : 0 < weightFactor j s := by
  unfold weightFactor
  positivity

theorem factor_mono (j : Shape) {s t : Index} (hst : s ⊆ t) :
    weightFactor j s ≤ weightFactor j t := by
  apply prod_le_prod_of_subset_of_one_le hst
  intro i hi hn
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem factor_compl (j : Shape) (s : Index) :
    weightFactor j s * weightFactor j sᶜ = (D j)^2 := by
  rw [weightFactor, weightFactor, prod_mul_prod_compl, prod_pow]
  rfl

def width (C : ℝ) (j : Shape) (s : Index) : ℝ := C / D j * weightFactor j s

theorem D_pos (j : Shape) : 0 < (D j : ℝ) := lt_of_lt_of_le zero_lt_one (D_one j)

theorem width_pos {C : ℝ} (hC : 0 < C) (j : Shape) (s : Index) : 0 < width C j s :=
  mul_pos (div_pos hC (D_pos j)) (by exact_mod_cast factor_pos j s)

theorem width_mono {C : ℝ} (hC : 0 ≤ C) (j : Shape) {s t : Index} (hst : s ⊆ t) :
    width C j s ≤ width C j t :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast factor_mono j hst) (div_nonneg hC (D_pos j).le)

@[simp] theorem width_empty (C : ℝ) (j : Shape) : width C j ∅ = C / D j := by
  simp [width, weightFactor]

theorem width_compl (C : ℝ) (j : Shape) (s : Index) :
    width C j s * width C j sᶜ = C^2 := by
  have hd := D_pos j
  rw [width, width, mul_mul_mul_comm, ← Nat.cast_mul, factor_compl, Nat.cast_pow]
  field_simp

theorem prod_width {C : ℝ} (hC : 0 < C) (j : Shape) :
    ∏ s, width C j s = C^16 := by
  let e : Index ≃ Index := ⟨compl,compl,compl_compl,compl_compl⟩
  have he : ∏ s : Index, width C j s = ∏ s : Index, width C j sᶜ :=
    Fintype.prod_equiv e _ _ (by intro s; simp [e])
  have hsq : (∏ s, width C j s)^2 = (C^16)^2 := by
    rw [pow_two]
    calc
      _ = (∏ s, width C j s) * ∏ s, width C j sᶜ := congrArg ((∏ s, width C j s) * ·) he
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [width_compl, prod_const, card_univ, card_index]
        ring
  exact (sq_eq_sq₀ (prod_nonneg fun s _ => (width_pos hC j s).le) (by positivity)).mp hsq

theorem prod_free (U : Index → ℝ) (Z : Finset Index) :
    (∏ s, if s ∈ Z then 1 else U s) * (∏ s ∈ Z, U s) = ∏ s, U s := by
  have he : ∏ s ∈ Z, U s = ∏ s, if s ∈ Z then U s else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  by_cases h : s ∈ Z <;> simp [h]


variable {X : Type}

/-- Pointwise upper bound with prescribed zero coefficients. -/
theorem zero_box_bound {C : ℝ} (hC : 0 < C) (j : Shape) (S : Finset X)
    (Z : Finset Index) (lift : X × Shape → Index → ℤ)
    (hwidth : ∀ s ∉ Z, 1 ≤ width C j s)
    (hmem : ∀ x ∈ S, ∀ n ∈ shears j, ∀ s, |(lift (x,n) s : ℝ)| ≤ width C j s)
    (hzero : ∀ x ∈ S, ∀ n ∈ shears j, ∀ s ∈ Z, lift (x,n) s = 0)
    (hinj : Set.InjOn lift ↑(S ×ˢ shears j)) :
    (S.card : ℝ) * (D j : ℝ)^2 * (∏ s ∈ Z, width C j s) ≤ 3^16 * C^16 := by
  let U (s : Index) := if s ∈ Z then (1 : ℝ) else width C j s
  have hU : ∀ s, (↑(1 : ℕ) : ℝ) ≤ U s := by
    intro s
    by_cases hs : s ∈ Z
    · simp [U, hs]
    · simpa [U, hs] using hwidth s hs
  have hmem' : ∀ x ∈ S, ∀ n ∈ shears j, ∀ s, |(lift (x,n) s : ℝ)| ≤ U s := by
    intro x hx n hn s
    by_cases hs : s ∈ Z
    · simp [U, hs, hzero x hx n hn s hs]
    · simpa [U, hs] using hmem x hx n hn s
  have h := shear_bound j S U (univ : Finset (Index → ZMod 1)) hU lift hmem'
    (by intros; exact mem_univ _) hinj
  have hu : Fintype.card (Index → ZMod 1) = 1 := by simp
  simp only [card_univ, hu, Nat.cast_one, one_pow, div_one, one_mul, card_index] at h
  refine (mul_le_mul_of_nonneg_right h (prod_nonneg fun s _ => (width_pos hC j s).le)).trans_eq ?_
  rw [mul_assoc, show (∏ s, U s) * (∏ s ∈ Z, width C j s) = _ from prod_free _ Z, prod_width hC]

/-- The three possible exceptional zero patterns in the irreducible cusp. -/
inductive Pattern (C : ℝ) (j : Shape) : Finset Index → Prop
  | base : Pattern C j {∅}
  | one (i : Fin 4) : Pattern C j {∅,{i}}
  | two (i k : Fin 4) (hne : i ≠ k) (hpair : 1 ≤ width C j {i,k}) :
      Pattern C j {∅,{i},{k}}

theorem Pattern.saving {C : ℝ} {j : Shape} {Z : Finset Index}
    (pat : Pattern C j Z) (hC : 1 ≤ C) :
    C ≤ (D j : ℝ)^2 * ∏ s ∈ Z, width C j s := by
  have hd := D_pos j
  have hc : 0 < C := by linarith
  have hsq : C ≤ C^2 := le_self_pow₀ hC (by decide)
  cases pat with
  | base =>
    rw [prod_singleton, width_empty]
    field_simp
    nlinarith [D_one j]
  | one i =>
    calc
      C ≤ C^2 := hsq
      _ ≤ C^2 * weightFactor j {i} := le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast factor_pos j {i})
      _ = _ := by
        rw [prod_insert (by simp), prod_singleton, width_empty, width]
        field_simp
  | two i k hne hpair =>
    calc
      C ≤ C^2 := hsq
      _ ≤ C^2 * width C j {i,k} := le_mul_of_one_le_right (by positivity) hpair
      _ = _ := by
        rw [prod_insert (by simp), prod_insert (by simp [hne]), prod_singleton, width_empty]
        simp [width, weightFactor, hne]
        field_simp


theorem Pattern.admissible {C : ℝ} {j : Shape} {Z : Finset Index}
    (pat : Pattern C j Z) (hC : 1 ≤ C)
    (hsing : ∀ i : Fin 4, {i} ∉ Z → 1 ≤ width C j {i}) :
    ∀ s ∉ Z, 1 ≤ width C j s := by
  intro s hs
  have hc := zero_le_one.trans hC
  by_cases ex : ∃ i ∈ s, ({i} : Index) ∉ Z
  · obtain ⟨i, hi, hzi⟩ := ex
    exact (hsing i hzi).trans (width_mono hc j (singleton_subset_iff.mpr hi))
  have hz : ∀ i ∈ s, ({i} : Index) ∈ Z := by
    intro i hi
    by_contra h
    exact ex ⟨i,hi,h⟩
  cases pat with
  | base =>
    have he : s = ∅ := eq_empty_of_forall_notMem (by
      intro i hi
      simpa using hz i hi)
    exact (hs (by simp [he])).elim
  | one i =>
    have hsub : s ⊆ {i} := by
      intro k hk
      simpa using hz k hk
    exact (hs (by simpa using subset_singleton_iff.mp hsub)).elim
  | two i k hne hp =>
    have hsub : s ⊆ {i,k} := by
      intro l hl
      simpa using hz l hl
    apply hp.trans (width_mono hc j _)
    apply insert_subset
    · by_contra hi
      have hh : s ⊆ {k} := by
        intro a ha
        exact (mem_insert.mp (hsub ha)).resolve_left (by rintro rfl; exact hi ha)
      rcases subset_singleton_iff.mp hh with rfl|rfl <;> simp at hs
    · apply singleton_subset_iff.mpr
      by_contra hk
      have hh : s ⊆ {i} := by
        intro a ha
        apply mem_singleton.mpr
        exact (mem_insert.mp (hsub ha)).resolve_right (by
          intro h
          rw [mem_singleton.mp h] at ha
          exact hk ha)
      rcases subset_singleton_iff.mp hh with rfl|rfl <;> simp at hs

theorem cusp_box_bound {C : ℝ} (hC : 1 ≤ C) (j : Shape) (S : Finset X)
    (Z : Finset Index) (pat : Pattern C j Z) (lift : X × Shape → Index → ℤ)
    (hsing : ∀ i : Fin 4, {i} ∉ Z → 1 ≤ width C j {i})
    (hmem : ∀ x ∈ S, ∀ n ∈ shears j, ∀ s, |(lift (x,n) s : ℝ)| ≤ width C j s)
    (hzero : ∀ x ∈ S, ∀ n ∈ shears j, ∀ s ∈ Z, lift (x,n) s = 0)
    (hinj : Set.InjOn lift ↑(S ×ˢ shears j)) :
    (S.card : ℝ) ≤ 3^16 * C^15 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  apply le_of_mul_le_mul_right _ hc
  refine (mul_le_mul_of_nonneg_left (pat.saving hC) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, mul_assoc (3^16 : ℝ), ← pow_succ]
  exact zero_box_bound hc j S Z lift (pat.admissible hC hsing) hmem hzero hinj


variable {m : ℕ} [NeZero m]

/-- Direct 16-coordinate estimate, uniform in the admissible residue set.
For a main shape, a nonzero integral first coefficient gives D ≤ C. -/
theorem main_moving_upper {C : ℝ} (hC : 0 < C) (J : Finset Shape) (S : Shape → Finset X)
    (A : Finset (Index → ZMod m)) (lift : Shape → X × Shape → Index → ℤ)
    (hmain : ∀ j ∈ J, (D j : ℝ) ≤ C)
    (hmem : ∀ j ∈ J, ∀ x ∈ S j, ∀ n ∈ shears j, ∀ s,
      |(lift j (x,n) s : ℝ)| ≤ width C j s)
    (htest : ∀ j ∈ J, ∀ x ∈ S j, ∀ n ∈ shears j,
      (fun s => (lift j (x,n) s : ZMod m)) ∈ A)
    (hinj : ∀ j ∈ J, Set.InjOn (lift j) ↑(S j ×ˢ shears j)) :
    (∑ j ∈ J, ((S j).card : ℝ)) ≤
      ((A.card : ℝ) / (m : ℝ)^16 + m / C) * (3^16 * C^16) * 16 := by
  apply moving_upper J (fun j => ((S j).card : ℝ)) hC (by positivity) (by positivity)
    (by positivity) (by intros; positivity)
  · intro j hj
    have hU (s : Index) (_ : s ∉ (∅ : Finset Index)) : 1 ≤ width C j s := by
      apply le_trans _ (width_mono hC.le j (empty_subset s))
      rw [width_empty, le_div_iff₀ (D_pos j), one_mul]
      exact hmain j hj
    simpa using zero_box_bound hC j (S j) ∅ (lift j) hU (hmem j hj)
      (by simp) (hinj j hj)
  · intro j hj hm
    have hU (s : Index) : (m : ℝ) ≤ width C j s := by
      apply le_trans _ (width_mono hC.le j (empty_subset s))
      rwa [width_empty, le_div_iff₀ (D_pos j)]
    simpa only [card_index, prod_width hC] using shear_bound j (S j) (width C j) A hU
      (lift j) (hmem j hj) (htest j hj) (hinj j hj)

theorem card_shapes (J : Finset Shape) (C : ℝ)
    (h : ∀ j ∈ J, ∀ i, (2 : ℝ)^j i ≤ C) :
    J.card ≤ (Nat.log 2 ⌊C⌋₊ + 1)^4 := by
  let t := range (Nat.log 2 ⌊C⌋₊ + 1)
  have hs : J ⊆ Fintype.piFinset fun _ : Fin 4 => t := by
    intro j hj
    apply Fintype.mem_piFinset.mpr
    intro i
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) ?_))
    apply Nat.le_floor
    simpa using h j hj i
  apply (card_le_card hs).trans
  simp [t, Fintype.card_piFinset]

end TwoMarked.RealCount
