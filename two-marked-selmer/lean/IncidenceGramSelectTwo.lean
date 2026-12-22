import IncidenceGramSelectOps

/-! # Explicit bounded choice of a nondegenerate ruling -/

noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Incidence.Gram

variable {K : Type} [Field K]

lemma plane_first (n : Fin 6) (G : Mat K) (i : Fin 4) :
    («over» K (plane n) * G) 0 i =
      ![G 0 i, G 2 i, G 0 i, G 1 i, G 0 i + G 2 i, G 0 i + G 1 i] n := by
  fin_cases n <;> simp [plane,«over»,Matrix.mul_apply,Fin.sum_univ_succ]

lemma plane_second (n : Fin 6) (G : Mat K) (i : Fin 4) :
    («over» K (plane n) * G) 1 i =
      ![G 1 i, G 3 i, G 2 i, G 3 i, G 1 i + G 3 i, G 2 i + G 3 i] n := by
  fin_cases n <;> simp [plane,«over»,Matrix.mul_apply,Fin.sum_univ_succ]

lemma find_rows [CharZero K] (G : Mat K) (hr : 1 < G.rank) :
    ∃ n : Fin 6, ∃ k l, minor («over» K (plane n)*G) 0 1 k l ≠ 0 := by
  by_contra! h
  apply hr.not_ge
  apply rank_of_zero_minors
  intro i j k l
  have hm (n : Fin 6) := h n k l
  simp only [minor, plane_first, plane_second] at hm
  have a : minor G 0 1 k l = 0 := hm 0
  have b : minor G 2 3 k l = 0 := hm 1
  have c : minor G 0 2 k l = 0 := hm 2
  have d : minor G 1 3 k l = 0 := hm 3
  have e : minor G 0 3 k l - minor G 1 2 k l = 0 := by
    have h4 : (G 0 k + G 2 k) * (G 1 l + G 3 l) -
        (G 0 l + G 2 l) * (G 1 k + G 3 k) = 0 := hm 4
    unfold minor at *
    linear_combination h4 - a - b
  have f : minor G 0 3 k l + minor G 1 2 k l = 0 := by
    have h5 : (G 0 k + G 1 k) * (G 2 l + G 3 l) -
        (G 0 l + G 1 l) * (G 2 k + G 3 k) = 0 := hm 5
    unfold minor at *
    linear_combination h5 - c - d
  have u : minor G 0 3 k l = 0 := by linear_combination (e+f)/2
  have v : minor G 1 2 k l = 0 := by linear_combination (f-e)/2
  have flip (p q : Fin 4) (he : minor G p q k l = 0) : minor G q p k l = 0 := by
    unfold minor at *
    linear_combination -he
  have diag (p : Fin 4) : minor G p p k l = 0 := by unfold minor; ring
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact a
  · exact c
  · exact u
  · exact flip _ _ a
  · exact diag 1
  · exact v
  · exact d
  · exact flip _ _ c
  · exact flip _ _ v
  · exact diag 2
  · exact b
  · exact flip _ _ u
  · exact flip _ _ d
  · exact flip _ _ b
  · exact diag 3

lemma top_minor [CharZero K] (X : IMat) (l : K) :
    minor (shift X l) 0 1 0 1 ≠ 0 ↔
      dot (X 0) (X 0) * dot (X 1) (X 1) - dot (X 0) (X 1)^2 ≠ 0 := by
  simp only [minor,shift_entry,dot_comm (X 1) (X 0)]
  have h₀ : (Orbit.J : Mat K) 0 0 = 0 := rfl
  have h₁ : (Orbit.J : Mat K) 0 1 = 0 := rfl
  have h₂ : (Orbit.J : Mat K) 1 0 = 0 := rfl
  have h₃ : (Orbit.J : Mat K) 1 1 = 0 := rfl
  rw [h₀,h₁,h₂,h₃]
  simp only [mul_zero,sub_zero,←sq]
  norm_cast

lemma inside_rows (n : Fin 3) (X : IMat) :
    (inside n * X) 0 = ![X 0,X 1,X 0 + X 1] n ∧
    (inside n * X) 1 = ![X 1,-X 0,X 1] n := by
  fin_cases n <;> constructor <;> funext i <;>
    simp [inside,Matrix.mul_apply,Fin.sum_univ_succ]

lemma choose_first (X : IMat)
    (h : dot (X 0) (X 0) * dot (X 1) (X 1) - dot (X 0) (X 1)^2 ≠ 0) :
    ∃ n, Nice (inside n * X) := by
  by_cases e : dot (X 0) (X 0) ≠ 0
  · refine ⟨0,?_⟩
    unfold Nice
    rw [(inside_rows ..).1,(inside_rows ..).2]
    exact ⟨e,h⟩
  by_cases f : dot (X 1) (X 1) ≠ 0
  · refine ⟨1,?_⟩
    unfold Nice
    rw [(inside_rows ..).1,(inside_rows ..).2]
    refine ⟨f,?_⟩
    change dot (X 1) (X 1) * dot (-X 0) (-X 0) - dot (X 1) (-X 0)^2 ≠ 0
    have hn (x y : Row) : dot x (-y) = -dot x y := by simp [dot]; ring
    rw [hn,dot_comm (-X 0),hn,neg_neg,hn,dot_comm (X 1) (X 0),neg_sq,mul_comm]
    exact h
  replace e := not_ne_iff.mp e
  replace f := not_ne_iff.mp f
  refine ⟨2,?_⟩
  unfold Nice
  rw [(inside_rows ..).1,(inside_rows ..).2]
  change dot (X 0 + X 1) (X 0 + X 1) ≠ 0 ∧
    dot (X 0 + X 1) (X 0 + X 1) * dot (X 1) (X 1) - dot (X 0 + X 1) (X 1)^2 ≠ 0
  have hs (x y z : Row) : dot (x+y) z = dot x z + dot y z := by simp [dot]; ring
  have ht (x y z : Row) : dot x (y+z) = dot x y + dot x z := by simp [dot]; ring
  simp only [hs,ht,dot_comm (X 1) (X 0),e,f,zero_add,add_zero,mul_zero,zero_sub]
  rw [e,f,mul_zero,zero_sub] at h
  refine ⟨?_,h⟩
  intro h0
  have he : dot (X 0) (X 1) = 0 := by omega
  exact h (by rw [he]; norm_num)

theorem select_two (X : IMat) {l : Kbar} (h : (shift X l).rank = 2) :
    ∃ c, Nice (changeRows c * X) := by
  have hsym : (shift X l)ᵀ = shift X l := by
    ext i j
    exact symmetric X l j i
  obtain ⟨n,i,j,hm⟩ := find_rows (shift X l) (by omega)
  have hh := principal _ _ hsym h hm
  rw [←shift_change (plane_preserves n),top_minor] at hh
  obtain ⟨k,hk⟩ := choose_first _ hh
  exact ⟨(n,k),by simpa only [changeRows,mul_assoc] using hk⟩

end TwoMarked.Incidence.Gram
