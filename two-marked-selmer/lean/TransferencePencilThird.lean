import TransferencePencilQuad

/-! # The third row lies on a nonzero determinant-pencil quadric -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

abbrev Position := Fin 2 × Fin 2

def unit (a : Position) : Block := fun i j => if (i,j) = a then 1 else 0

theorem basis_isotropic (a : Position) : inner (unit a) (unit a) = 0 := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;> simp [unit,inner]

theorem some_pivot {u : Block} (hu : inner u u ≠ 0) :
    ∃ a : Position, inner u (unit a) ≠ 0 := by
  by_contra! h
  have h₀ := h (1,1)
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  have h₃ := h (0,0)
  simp [inner,unit] at h₀ h₁ h₂ h₃
  exact hu (by simp [inner,h₀,h₁])

def others (a : Position) : Finset Position := univ.erase a

theorem card_others (a : Position) : (others a).card = 3 := by
  simp [others,card_erase_of_mem]

def outside (a : Position) (x : Block) (i : ↥(others a)) := x i.val.1 i.val.2

theorem eq_outside {a : Position} {x y : Block} (he : outside a x = outside a y) :
    ∃ m : ℤ, y-x = m • unit a := by
  refine ⟨y a.1 a.2 - x a.1 a.2,?_⟩
  funext i j
  by_cases hi : (i,j) = a
  · subst a; simp [unit]
  have h' : (i,j) ∈ others a := mem_erase.mpr ⟨hi,mem_univ _⟩
  have h : x i j = y i j := congrFun he ⟨(i,j),h'⟩
  simp [h,unit,hi]

theorem unit_line {a : Position} {d e : Block}
    (hd : ∃ m : ℤ, d = m • unit a) (he : ∃ n : ℤ, e = n • unit a) :
    ∃ m n : ℤ, m • d = n • e ∧ ¬ (m = 0 ∧ n = 0) := by
  obtain ⟨b,rfl⟩ := hd
  obtain ⟨c,rfl⟩ := he
  by_cases hb : b = 0
  · exact ⟨1,0,by simp [hb],by simp⟩
  exact ⟨c,b,smul_comm c b _,fun h => hb h.2⟩

theorem third_card {r : ℝ} (hr : 1 ≤ r) {u : Block} (hu : inner u u ≠ 0)
    (S : Finset Block) (hb : ∀ x ∈ S, Bounded r x)
    (hq : ∀ x ∈ S, inner u u * inner x x = (inner u x)^2) :
    (S.card : ℝ) ≤ 54*r^3 := by
  obtain ⟨a,ha⟩ := some_pivot hu
  let T := Fintype.piFinset fun _ : ↥(others a) => segment r
  have hc : (T.card : ℝ) ≤ (3*r)^3 := by
    simp only [T,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe,
      card_others,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (segment_size hr) _
  have ht (x) (hx : x ∈ S) : ∃ b ∈ T, outside a x = b :=
    ⟨_, Fintype.mem_piFinset.mpr (fun i => mem_segment.mpr (hb _ hx _ _)),rfl⟩
  apply le_trans _ (show (T.card:ℝ)*2 ≤ 54*r^3 by linarith)
  apply cover S _ (fun b x => outside a x = b) ht
  intro b _ V hv he
  have hq' (x) (hx : x ∈ V) : quad u 0 x = 0 := by
    rw [quad,sub_zero,hq _ (hv hx),sub_self]
  apply quad_card V (fun d => ∃ m : ℤ, d = m • unit a) hq'
    (fun x hx y hy => eq_outside ((he _ hx).trans (he _ hy).symm))
    (fun _ _ hd he => unit_line hd he)
  rintro _ ⟨m,rfl⟩ h
  rw [inner_smul,inner_smul,inner_symm (m • unit a),inner_smul,basis_isotropic,
    mul_zero,mul_zero,mul_zero] at h
  rw [(mul_eq_zero.mp (sq_eq_zero_iff.mp h.symm)).resolve_right ha, zero_smul]

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.third_card
