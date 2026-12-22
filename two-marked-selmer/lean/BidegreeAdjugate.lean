import BidegreeFibres

/-!
# The normal to a rank-three image

Each nonzero cofactor supplies both a normal and a complementary
invertible three-by-three submatrix. The latter makes every other
normal proportional to the first.
-/

namespace TwoMarked.Bidegree

open Matrix Finset

variable {A : Mat} {r s : Fin 3 → Fin 4} {i j : Fin 4} {n : Normal}

lemma complement_of_inj (hr : Function.Injective r) :
    ∃ i : Fin 4, ∃ σ : Equiv.Perm (Fin 3), i.succAbove ∘ σ = r := by
  have hn : ¬ Function.Surjective r := by
    intro h
    have := Fintype.card_le_of_surjective r h
    simp at this
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  choose g hg using fun j => Fin.exists_succAbove_eq (hi j)
  have h₁ : Function.Injective g := by
    intro a b h
    apply hr
    rw [← hg a,← hg b,h]
  exact ⟨i,Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨h₁,rfl⟩),funext hg⟩

lemma high_cofactor (h : ¬ Low A) : ∃ i j, A.adjugate i j ≠ 0 := by
  unfold Low at h
  push Not at h
  obtain ⟨r,s,hd⟩ := h
  have hr : Function.Injective r := by
    intro a b he
    by_contra hne
    exact hd (det_zero_of_row_eq hne (by funext i; simp [he]))
  have hs : Function.Injective s := by
    intro a b he
    by_contra hne
    exact hd (det_zero_of_column_eq hne (by intro i; simp [he]))
  obtain ⟨j,σ,rfl⟩ := complement_of_inj hr
  obtain ⟨i,τ,rfl⟩ := complement_of_inj hs
  refine ⟨i,j,?_⟩
  have hh := abs_det_submatrix_equiv_equiv σ τ (A.submatrix j.succAbove i.succAbove)
  rw [submatrix_submatrix] at hh
  rw [adjugate_fin_succ_eq_det_submatrix]
  apply mul_ne_zero (by simp)
  rwa [← abs_ne_zero,← hh,abs_ne_zero]

lemma zero_at_pivot (h : A.adjugate i j ≠ 0) (hn : Kills n A) (hz : n j = 0) :
    ∀ k, n k = 0 := by
  let M := A.submatrix j.succAbove i.succAbove
  have hd : M.det ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix] at h
    exact right_ne_zero_of_mul h
  have hs (u : Fin 3) : ∑ k, n (j.succAbove k) * M k u = 0 := by
    have h₁ := hn (i.succAbove u)
    rw [Fin.sum_univ_succAbove _ j,hz,zero_mul,zero_add] at h₁
    exact h₁
  intro k
  by_cases hk : k = j
  · exact hk ▸ hz
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
  apply mul_right_cancel₀ hd
  rw [zero_mul]
  calc
    _ = ∑ k, n (j.succAbove k) * (M * M.adjugate) k l := by
      simp [mul_adjugate, Matrix.one_apply]
    _ = ∑ u, (∑ k, n (j.succAbove k) * M k u) * M.adjugate u l := by
      simp only [Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [hs]

lemma normal_proportional (h : A.adjugate i j ≠ 0) {m : Normal} (hn : Kills n A)
    (hm : Kills m A) (k : Fin 4) : n j*m k = m j*n k := by
  have hv : Kills (fun l => n j*m l - m j*n l) A := by
    intro u
    simp only [sub_mul, mul_assoc,sum_sub_distrib,←mul_sum,hm u,hn u,mul_zero,sub_zero]
  exact sub_eq_zero.mp (zero_at_pivot h hv (by ring) k)

lemma adj_kills (h : A.det = 0) (i : Fin 4) : Kills (A.adjugate i) A := by
  intro j
  change (A.adjugate * A) i j = 0
  rw [adjugate_mul,h,zero_smul]
  rfl

lemma adj_rank_one (h : A.adjugate i j ≠ 0) (hd : A.det = 0) (k l : Fin 4) :
    A.adjugate i j * A.adjugate k l = A.adjugate k j * A.adjugate i l :=
  normal_proportional h (adj_kills hd i) (adj_kills hd k) l


lemma primitive_dvd {a b : ℤ} (hn : Primitive n) (h : ∀ i, a ∣ b * n i) : a ∣ b := by
  obtain ⟨u,hu⟩ := hn
  rw [←mul_one b,←hu,mul_sum]
  exact dvd_sum fun i _ => by rw [←mul_assoc]; exact dvd_mul_of_dvd_left (h i) _

lemma primitive_ne (hn : Primitive n) : ∃ j, n j ≠ 0 := by
  obtain ⟨u,hu⟩ := hn
  by_contra! h
  simp [h] at hu

lemma primitive_factor (hn : Primitive n) (hj : n j ≠ 0)
    {u : Normal} (h : ∀ k, n j * u k = u j * n k) :
    ∃ c, ∀ k, u k = c * n k := by
  have hd : n j ∣ u j := primitive_dvd hn (fun i => by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,fun k => mul_left_cancel₀ hj ?_⟩
  rw [h,hc,mul_assoc]

lemma kills_singular (hn : Primitive n) (hk : Kills n A) : A.det = 0 := by
  obtain ⟨j,hj⟩ := primitive_ne hn
  apply mul_left_cancel₀ hj
  rw [mul_zero]
  calc
    _ = ∑ k, n k * (A * A.adjugate) k j := by simp [mul_adjugate,Matrix.one_apply]
    _ = ∑ i, (∑ k, n k * A k i) * A.adjugate i j := by
      simp only [Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [hk _]

lemma primitive_adjugate (hA : A.IsSymm) (h : ¬Low A) (hn : Primitive n) (hk : Kills n A) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i j, A.adjugate i j = c * n i * n j := by
  obtain ⟨i,j,hij⟩ := high_cofactor h
  have hj : n j ≠ 0 := by
    obtain ⟨l,hl⟩ := primitive_ne hn
    exact fun hz => hl (zero_at_pivot hij hk hz l)
  have hd := kills_singular hn hk
  choose a ha using fun r => primitive_factor hn hj (normal_proportional hij hk (adj_kills hd r))
  have he : ∀ k, n j * a k = a j * n k := by
    intro k
    rw [mul_comm,←ha,←ha]
    exact hA.adjugate.apply j k
  obtain ⟨c,hc⟩ := primitive_factor hn hj he
  have hv (u v : Fin 4) : A.adjugate u v = c * n u * n v := by rw [ha,hc]
  exact ⟨c,fun h₀ => hij (by rw [hv,h₀,zero_mul,zero_mul]),hv⟩

variable {p R : ℕ} {x y : ℤ} {z : Form}

lemma adj_dvd [NeZero p] (hz : z ∈ shortDual p x y R) (i j : Fin 4) :
    (p:ℤ)^4 ∣ (mat z).adjugate i j := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  exact dvd_mul_of_dvd_right (short_minor_dvd hz (by decide : 1 ≤ 3)
    (slots ∘ j.succAbove) (slots ∘ i.succAbove)) _

lemma adj_bound (hz : z ∈ shortDual p x y R) (i j : Fin 4) :
    |(mat z).adjugate i j| ≤ 6*(R:ℤ)^3 := by
  rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h := Matrix.det_le (A:=(mat z).submatrix j.succAbove i.succAbove)
    (abv:=AbsoluteValue.abs) (x:=(R:ℤ)) (fun i j => mat_bound hz _ _)
  rw [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num [Nat.factorial] at h
  exact h


theorem normal_range [NeZero p] (hz : z ∈ shortDual p x y R)
    (h : ¬Low (mat z)) (hn : Primitive n) (hk : Kills n (mat z)) (i : Fin 4) :
    p^4*(n i).natAbs^2 ≤ 6*R^3 := by
  obtain ⟨c,hc,he⟩ := primitive_adjugate (mat_symm z) h hn hk
  have hd : (p:ℤ)^4 ∣ c := by
    apply primitive_dvd hn
    intro k
    apply primitive_dvd hn
    intro l
    rw [←he]
    exact adj_dvd hz _ _
  have hl : (p:ℤ)^4 ≤ |c| := Int.le_of_dvd (abs_pos.mpr hc) ((dvd_abs _ _).mpr hd)
  have h₁ := adj_bound hz i i
  rw [he,mul_assoc,←pow_two,abs_mul,abs_of_nonneg (sq_nonneg (n i))] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hl (sq_nonneg (n i))).trans h₁
  rw [←sq_abs (n i), ←Int.natCast_natAbs] at h₂
  exact_mod_cast h₂

theorem normal_exists [NeZero p] (hz : z ∈ shortDual p x y (dualRadius p))
    (h : ¬Low (mat z)) :
    ∃ n, Primitive n ∧ Kills n (mat z) := by
  obtain ⟨i,j,hij⟩ := high_cofactor h
  have hd : (mat z).det = 0 := by
    unfold mat
    rw [det_submatrix_equiv_self]
    exact short_singular hz
  obtain ⟨d,n,hd',he,hg⟩ := primitive_part ((mat z).adjugate i) hij
  obtain ⟨a,ha⟩ := gcd_eq_sum_mul univ n
  rw [hg] at ha
  refine ⟨n,⟨a,ha.symm⟩,?_⟩
  intro k
  apply mul_left_cancel₀ hd'
  rw [mul_zero, mul_sum,←adj_kills hd i k]
  exact sum_congr rfl fun l _ => by rw [he,mul_assoc]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.normal_range
#print axioms TwoMarked.Bidegree.normal_exists
