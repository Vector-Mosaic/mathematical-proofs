import TVCount

/-!
# Packing intervals after reduced fractions

At scale R a set of disjoint intervals of width y after fractions
with denominators between NR/8 and NR fits in [0,65].
-/

noncomputable section
namespace PrimeTwists.Moment
open MeasureTheory Set

def rowA (N : ℕ) (i : ℕ × ℕ) := 1 + N*i.2
def rowC (N : ℕ) (i : ℕ × ℕ) := N*i.1
def start (N : ℕ) (i : ℕ × ℕ) : ℝ := (rowA N i : ℝ) / rowC N i
def arc (N : ℕ) (y : ℝ) (i : ℕ × ℕ) := Ioc (start N i) (start N i + y)

variable {N R : ℕ} [NeZero N] {y : ℝ} {i j : ℕ × ℕ}

omit [NeZero N] in
theorem row_coprime (hi : i ∈ rows N R) : (rowA N i).Coprime (rowC N i) :=
  (coprime_num N i.2).mul_right ((mem_rows N R).mp hi).2.2.2.symm

theorem row_bounds (hi : i ∈ rows N R) :
    0 < rowC N i ∧ rowC N i ≤ N*R ∧ N*R ≤ 8 * rowC N i ∧ rowA N i ≤ 64 * rowC N i := by
  obtain ⟨hm,hm',hk,_⟩ := (mem_rows N R).mp hi
  have hN := NeZero.pos N
  have hb : N*R ≤ 8 * rowC N i := calc
    _ ≤ N * (i.1 * 8) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold rowC; ring
  refine ⟨Nat.mul_pos hN (by omega), Nat.mul_le_mul_left _ hm', hb, ?_⟩
  calc
    _ ≤ N*(i.2+1) := by rw [rowA, mul_add, mul_one]; omega
    _ ≤ N*(8*R) := Nat.mul_le_mul_left _ hk
    _ = 8*(N*R) := by ring
    _ ≤ 8*(8*rowC N i) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem arc_subset (hi : i ∈ rows N R) (hy : y ≤ 1) : arc N y i ⊆ Ioc 0 65 := by
  obtain ⟨hc,_,_,ha⟩ := row_bounds hi
  have hx : start N i ≤ 64 := (div_le_iff₀ (by positivity : (0:ℝ) < rowC N i)).mpr
    (by exact_mod_cast ha)
  exact Ioc_subset_Ioc (by unfold start; positivity) (by linarith)

private theorem row_distinct (hi : i ∈ rows N R) (hj : j ∈ rows N R) (hne : i ≠ j) :
    rowA N i * rowC N j ≠ rowA N j * rowC N i := by
  intro h
  have hci : rowC N i ∣ rowC N j := (row_coprime hi).symm.dvd_of_dvd_mul_left
    (h.symm ▸ dvd_mul_left _ _)
  have hcj : rowC N j ∣ rowC N i := (row_coprime hj).symm.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_left _ _)
  have hc := Nat.dvd_antisymm hci hcj
  rw [hc] at h
  have ha := Nat.mul_right_cancel (row_bounds hj).1 h
  apply hne
  exact Prod.ext (Nat.mul_left_cancel (NeZero.pos N) hc)
    (Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel ha))

private theorem gap (hi : i ∈ rows N R) (hj : j ∈ rows N R)
    (h : rowA N i * rowC N j < rowA N j * rowC N i)
    (hy : 0 < y) (hwidth : y * (↑(N*R) : ℝ)^2 ≤ 1) :
    start N i + y ≤ start N j := by
  obtain ⟨hi₀,hi₁,_⟩ := row_bounds hi
  obtain ⟨hj₀,hj₁,_⟩ := row_bounds hj
  have hp : (0:ℝ) < rowC N i := by exact_mod_cast hi₀
  have hq : (0:ℝ) < rowC N j := by exact_mod_cast hj₀
  have hd : y * (rowC N j * (rowC N i : ℝ)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hy.le) hwidth
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hj₁ hi₁
  have hb : (rowA N i : ℝ) * rowC N j + 1 ≤ (rowA N j : ℝ) * rowC N i := by
    exact_mod_cast h
  unfold start
  rw [← le_sub_iff_add_le', div_sub_div _ _ hq.ne' hp.ne', le_div_iff₀ (mul_pos hq hp)]
  linarith

theorem disjoint_arcs (hy : 0 < y) (hwidth : y * (↑(N*R) : ℝ)^2 ≤ 1) :
    (↑(rows N R) : Set (ℕ × ℕ)).PairwiseDisjoint (arc N y) := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne (row_distinct hi hj hne) with h | h
  · exact Ioc_disjoint_Ioc_of_le (gap hi hj h hy hwidth)
  · exact (Ioc_disjoint_Ioc_of_le (gap hj hi h hy hwidth)).symm

theorem packed_mean (hy : 0 < y) (hy' : y ≤ 1) (hwidth : y * (↑(N*R) : ℝ)^2 ≤ 1)
    (F : ℝ → ℝ) (hF : Continuous F) (hF₀ : ∀ x, 0 ≤ F x)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ rows N R, ∀ x ∈ arc N y i, b ≤ F x) :
    (R : ℝ)^2 * y * b ≤ ∫ x in Ioc (0 : ℝ) 65, F x := by
  let S := ⋃ i ∈ rows N R, arc N y i
  have hs : S ⊆ Ioc 0 65 := iUnion₂_subset fun _ hi => arc_subset hi hy'
  have hm : MeasurableSet S := Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)
  have hv : volume.real S = (rows N R).card * y := by
    unfold S
    rw [measureReal_biUnion_finset (disjoint_arcs hy hwidth)
      (fun _ _ => measurableSet_Ioc) (fun _ _ => measure_Ioc_lt_top.ne)]
    simp [arc, Real.volume_real_Ioc, max_eq_left hy.le]
  have hge : ∀ x ∈ S, b ≤ F x := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    exact h i hi x hx'
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hs) measure_Ioc_lt_top).ne
  calc
    _ ≤ ((rows N R).card : ℝ) * y * b := by
      gcongr
      exact_mod_cast card_rows N R
    _ = volume.real S • b := by rw [hv, smul_eq_mul]
    _ ≤ ∫ x in S, F x := setIntegral_ge_of_const_le hm hfin hge (hF.integrableOn_Ioc.mono_set hs)
    _ ≤ _ := setIntegral_mono_set hF.integrableOn_Ioc (ae_of_all _ hF₀)
      (ae_of_all _ fun _ hx => hs hx)

#print axioms packed_mean

end PrimeTwists.Moment
