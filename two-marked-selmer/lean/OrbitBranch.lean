import OrbitPencil

/-! Every first-slot branch of the zero section is in the orbit
of infinity by a unique stabilizer transformation. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap

variable {K : Type} [Field K] [CharZero K] {a b r s : K}

theorem shift_root (hd : (weier a b r s).Δ ≠ 0) (t : K)
    (ht : eval (cubicForm a b r s) 1 t = 0) :
    ∃ g : G K, shiftAt (B0 a b r s) t (derivAt a r s t (-(a*t+b)/2)) g := by
  apply torsion_shift
  · rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation_iff_curve,curve]
    rw [eval_cubicForm] at ht
    linear_combination -ht / 4
  · ring

theorem root_to_infinity (hd : (weier a b r s).Δ ≠ 0) (v : Fin 2 → K)
    (he : eval (quarticOf (B0 a b r s) 0) (v 0) (v 1) = 0) :
    ∃ f : G' K, f • B0 a b r s = B0 a b r s ∧ (v ᵥ* f.val 0) 0 = 0 := by
  by_cases h : v 0 = 0
  · exact ⟨1,one_smul _ _,by simpa using h⟩
  rw [quarticOf_B0] at he
  change eval (cubicForm a b r s) _ _ = _ at he
  have hh : eval (cubicForm a b r s) 1 ((v 0)⁻¹ * v 1) = 0 := by
    rw [← inv_mul_cancel₀ h,eval_rescale,he,mul_zero]
  obtain ⟨_,f,rfl,hB,c,_,hc⟩ := shift_root hd _ hh
  refine ⟨f,hB,?_⟩
  simp [hc,vecMul,dotProduct,xMatrix,Fin.sum_univ_two]
  field_simp
  ring

variable [IsAlgClosed K]

theorem infinity_free (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) (f : G' K)
    (h : f • B0 a b r s = B0 a b r s) (hz : f.val 0 1 0 = 0) :
    project f = 1 := by
  obtain ⟨T,hT,he⟩ := (inclusion_stabilizer hd hr (project f)).mp h
  rcases T with _|⟨x,y,hxy⟩
  · exact he.symm.trans (inclusion_zero _ _ _ _ hT)
  have hh := (inclusion_some hxy hT).infinity
  rw [he] at hh
  obtain ⟨e,he',hn,_⟩ := hh
  obtain ⟨_,_,hc⟩ := (project_eq _ _).mp he'
  exact False.elim (hn (by rw [hc,Matrix.smul_apply,hz,smul_zero]))

theorem marked_transporter (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    {B : Mat K} (hb : label B = (a,b,r,s)) (v : Fin 2 → K)
    (he : eval (quarticOf B 0) (v 0) (v 1) = 0) :
    ∃ g : G' K, g • B0 a b r s = B ∧ (v ᵥ* g.val 0) 0 = 0 := by
  obtain ⟨g,hg⟩ := (smooth_fiber hd hr).mp hb
  obtain ⟨f,rfl⟩ := project_surjective g
  change f • B0 a b r s = B at hg
  rw [← hg] at he
  obtain ⟨t,ht,he'⟩ := root_to_infinity hd _ (row_root (g := f) he)
  exact ⟨f*t,by rw [mul_smul,ht,hg],by rwa [G'.val_mul,Pi.mul_apply,← vecMul_vecMul]⟩

theorem marked_unique (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    {f g : G' K} (h : f • B0 a b r s = g • B0 a b r s)
    {v : Fin 2 → K} (hv : v ≠ 0) (hf : (v ᵥ* f.val 0) 0 = 0) (hg : (v ᵥ* g.val 0) 0 = 0) :
    project f = project g := by
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  apply infinity_free hd hr
  · rw [mul_smul,← h,inv_smul_smul]
  have hn : (v ᵥ* f.val 0) 1 ≠ 0 := fun h1 =>
    row_nonzero hv f 0 (funext fun i => by fin_cases i <;> assumption)
  have hm : ((v ᵥ* f.val 0) ᵥ* (f⁻¹*g).val 0) 0 = 0 := by
    rw [vecMul_vecMul,G'.val_mul,G'.val_inv,Pi.mul_apply,Pi.inv_apply,
      Matrix.mul_nonsing_inv_cancel_left _ _ (f.isUnit_det 0), hg]
  rw [vecMul_apply,dotProduct,Fin.sum_univ_two,hf,zero_mul,zero_add] at hm
  exact (mul_eq_zero.mp hm).resolve_left hn

end TwoMarked.Orbit
