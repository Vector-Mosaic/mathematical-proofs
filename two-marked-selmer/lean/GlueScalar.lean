import GlueLocal
import GlueFixed

/-! # Integral classes from four projectively integral matrices -/
open TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue
variable {p : ℕ} [Fact p.Prime]

theorem scalar_norm_prod (g : G' ℚ_[p]) (u : Fin 4 → ℚ_[p])
    (hu : ∀ i, LocalUnit (u i • g.val i)) : ‖∏ i, u i‖ = 1 := by
  have hh : ∏ i, ‖(u i • g.val i).det‖ = 1 := Finset.prod_eq_one fun i _ => (hu i).2
  rw [← norm_prod] at hh
  simp only [Matrix.det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow,
    ← factor_eq_prod, g.property, mul_one, norm_pow] at hh
  nlinarith [norm_nonneg (∏ i, u i)]

theorem project_mem_K_iff (g : G' ℚ_[p]) :
    project g ∈ K p ↔ ∀ i, ∃ u : ℚ_[p], LocalUnit (u • g.val i) := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_K.mp h
    obtain ⟨c,_,hc⟩ := (project_eq _ _).mp he
    exact fun i => ⟨c i, by rw [← hc]; exact mem_integral.mp hv i⟩
  · intro h
    choose u hu using h
    let d := ∏ i, u i
    have hd : ‖d‖ = 1 := scalar_norm_prod g u hu
    have hd0 := norm_ne_zero_iff.mp (show ‖d‖ ≠ 0 by rw [hd]; exact one_ne_zero)
    let e := fun i : Fin 4 => if i = 0 then d⁻¹ else (1 : ℚ_[p])
    let c := fun i => e i * u i
    have hc : ∏ i, c i = 1 := by
      unfold c
      rw [Finset.prod_mul_distrib, Fin.prod_univ_four]
      simpa [e,d] using inv_mul_cancel₀ hd0
    rw [← G'.project_scale g c hc]
    apply project_mem_K
    apply mem_integral.mpr
    intro i
    change LocalUnit ((e i * u i) • g.val i)
    rw [mul_smul]
    apply LocalUnit.smul (hu i)
    unfold e
    split <;> simp [hd]

end TwoMarked.Glue
