import IncidenceMultipleFactors

/-! # Two geometrically different singular flags

In the absence of a decomposable kernel in every slot order, a second flag
must differ in at least two slots. Put those two slots first. The resulting
two isotropic vectors pair nontrivially, so symmetry forces their eigenvalues
to agree. They supply two independent vectors in one shifted kernel.
-/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Matrix hiding J
open TwoMarked.Orbit (J Mat)
variable {K : Type} [Field K]

private theorem equal_root {X : Gram.IMat} {a b : Fin 4 → K} {l m : K}
    (ha : Gram.shift X l *ᵥ a = 0) (hb : Gram.shift X m *ᵥ b = 0)
    (hab : a ⬝ᵥ J *ᵥ b ≠ 0) : l = m := by
  have ht : (Gram.shift X l)ᵀ = Gram.shift X l :=
    Matrix.ext (fun i j => Gram.symmetric X l j i)
  have h : a ⬝ᵥ (Gram.shift X l *ᵥ b) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht,ha,zero_dotProduct]
  rw [Gram.shift,sub_mulVec,sub_eq_zero] at hb
  rw [Gram.shift,sub_mulVec,hb,smul_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at h
  exact mul_right_cancel₀ hab h.symm

private theorem rank_le_two {A : Mat K} {a b : Fin 4 → K}
    (ha : A *ᵥ a = 0) (hb : A *ᵥ b = 0)
    (hab : a ⬝ᵥ J *ᵥ b ≠ 0) (hbb : b ⬝ᵥ J *ᵥ b = 0) : A.rank ≤ 2 := by
  let x : LinearMap.ker A.mulVecLin := ⟨a,ha⟩
  let y : LinearMap.ker A.mulVecLin := ⟨b,hb⟩
  have hi : LinearIndependent K ![x,y] := by
    rw [linearIndependent_fin2]
    change y ≠ 0 ∧ ∀ t : K, t • y ≠ x
    constructor
    · intro h
      have : b = 0 := congrArg Subtype.val h
      exact hab (by simp [this])
    · intro t h
      have : t • b = a := congrArg Subtype.val h
      exact hab (by rw [← this,smul_dotProduct,hbb,smul_zero])
  have hl := hi.fintype_card_le_finrank
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  simp only [Fintype.card_fin] at hl
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  unfold Matrix.rank
  omega

private theorem place_pair {i j : Fin 4} (hne : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j := by
  let s := Equiv.swap 0 i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hj : 0 ≠ s.symm j := by
    intro h
    exact hne (by rw [← hs,h,s.apply_symm_apply])
  refine ⟨(Equiv.swap 1 (s.symm j)).trans s, ?_, ?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) hj,hs]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,s.apply_symm_apply]

private theorem differing_rows {B : Tensor} {v w : Frame K}
    (hv : Singular B v) (hw : Singular B w)
    (hne : ¬ Same v w) (hn : ∀ σ, ¬ Decomposable K (flat σ B)) :
    ∃ π : Equiv.Perm (Fin 4),
      wedge (v (π 0)) (w (π 0)) ≠ 0 ∧ wedge (v (π 1)) (w (π 1)) ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hne
  have hex : ∃ j, i ≠ j ∧ wedge (v j) (w j) ≠ 0 := by
    by_contra! hall
    let π := Equiv.swap 0 i
    have hπ : π 0 = i := Equiv.swap_apply_left _ _
    have h₂ : i ≠ π 2 := by rw [← hπ, π.injective.ne_iff]; decide
    have h₃ : i ≠ π 3 := by rw [← hπ, π.injective.ne_iff]; decide
    exact hi (by rw [← hπ]; exact hv.common_columns hw π (hn π) (hall _ h₂) (hall _ h₃))
  obtain ⟨j,hij,hj⟩ := hex
  obtain ⟨π,h₀,h₁⟩ := place_pair hij
  exact ⟨π,by rw [h₀]; exact hi,by rw [h₁]; exact hj⟩

theorem multiple_over {B : Tensor} {v w : Frame K}
    (hv : Singular B v) (hw : Singular B w) (hne : ¬ Same v w) :
    ∃ π, Decomposable K (flat π B) ∨
      ∃ l : K, l ≠ 0 ∧ (Gram.shift (flat π B) l).rank ≤ 2 := by
  by_cases hd : ∃ π, Decomposable K (flat π B)
  · obtain ⟨π,hπ⟩ := hd
    exact ⟨π,.inl hπ⟩
  push Not at hd
  obtain ⟨π,h₀,h₁⟩ := differing_rows hv hw hne hd
  obtain ⟨l,hl,hv'⟩ := hv.eigen π hd
  obtain ⟨m,_,hw'⟩ := hw.eigen π hd
  have hp : pureVec (v (π 0)) (v (π 1)) ⬝ᵥ
      J *ᵥ pureVec (w (π 0)) (w (π 1)) ≠ 0 :=
    by rw [pureVec_J]; exact mul_ne_zero h₀ h₁
  obtain rfl := equal_root hv' hw' hp
  refine ⟨π,.inr ⟨l,hl,rank_le_two hv' hw' hp ?_⟩⟩
  simp [pureVec_J,wedge,mul_comm]

theorem multiple {B : Tensor} {v w : Frame Gram.Kbar}
    (hv : Singular B v) (hw : Singular B w) (hne : ¬ Same v w) :
    ∃ π, Decomposable Gram.Kbar (flat π B) ∨ Gram.RankLe 2 (flat π B) :=
  multiple_over hv hw hne

end TwoMarked.Incidence.Geometric
