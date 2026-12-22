import IncidenceGeometric

/-! Selecting one of the two affine charts in each binary factor. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {B : Fin 16 → R} {v w : Frame K}

theorem Normal.adapted (h : Normal v w) : Adapted v w := by
  intro i
  rcases h i with ⟨a,b⟩|⟨a,b⟩ <;> simp [wedge,a,b]

theorem Unique.scale (h : Unique B v) (c : Fin 4 → K) :
    Unique B (fun i j => c i * v i j) := by
  intro y hy i
  have hi := h y hy i
  unfold wedge at hi ⊢
  linear_combination c i * hi

theorem Singular.exists_normal (h : Singular B v) :
    ∃ (c : Fin 4 → K) (w : Frame K), (∀ i, c i ≠ 0) ∧ Normal (fun i j => c i * v i j) w := by
  have hx (i : Fin 4) : ∃ c : K, ∃ w : Row K, c ≠ 0 ∧
      ((c*v i 0 = 1 ∧ w = ![0,1]) ∨ ((fun j => c*v i j) = ![0,1] ∧ w = ![1,0])) := by
    by_cases hi : v i 0 = 0
    · have hj : v i 1 ≠ 0 := by
        intro he
        apply h.1 i
        funext j
        fin_cases j
        · exact hi
        · exact he
      refine ⟨(v i 1)⁻¹,![1,0],inv_ne_zero hj,Or.inr ⟨?_,rfl⟩⟩
      funext j
      fin_cases j <;> simp [hi,hj]
    exact ⟨(v i 0)⁻¹,![0,1],inv_ne_zero hi,Or.inl ⟨inv_mul_cancel₀ hi,rfl⟩⟩
  choose c w hc using hx
  exact ⟨c,w,fun i => (hc i).1,fun i => (hc i).2⟩

end TwoMarked.Incidence.Geometric
