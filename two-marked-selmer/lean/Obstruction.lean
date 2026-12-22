import ObstructionProduct

/-!
# A local-global principle for the effective four-slot group

A locally constant Galois cocycle with values in the group acting on
hypercubes is a coboundary if it is one at every completion. The proof
uses the diagonal conic descent in ObstructionConic, with no appeal to
the Brauer group exact sequence.
-/

noncomputable section
open TwoMarked.Selmer
open TwoMarked.Orbit (G' project project_eq γ factor factor_eq_prod factor_mul)
namespace TwoMarked.Obstruction

lemma fixed_factor {c : G → GroupK} {U : Fin 4 → M₂ K} {d : G → Fin 4 → K}
    (hd : ∀ σ, ∏ i, d σ i = 1)
    (he : ∀ σ i, U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (U i))
    (σ : G) : auto σ (factor U) = factor U := by
  calc
    auto σ (factor U) = factor (U * (lift c σ).val) := by
      rw [factor_eq_prod,factor_eq_prod, map_prod]
      simp only [Pi.mul_apply, he, Matrix.det_smul, ← RingHom.map_det]
      rw [Finset.prod_mul_distrib, Finset.prod_pow,hd,one_pow,one_mul]
    _ = factor U := by rw [factor_mul,(lift c σ).property,mul_one]

/-- A single constant change of basis makes the determinant product one. -/
theorem trivial (c : G → GroupK) (lc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    (real : LocalTrivial c ℝ)
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, LocalTrivial c ℚ_[p]) :
    ∃ u : GroupK, ∀ σ : G, c σ = u⁻¹ * γ ℚ σ u := by
  obtain ⟨U,d,hu,hd,he⟩ := normalize lc hm real padic
  let A : Fin 4 → M₂ K := ![!![(factor U)⁻¹,0;0,1],1,1,1]
  have hA (σ : G) (i : Fin 4) : (auto σ).mapMatrix (A i) = A i := by
    fin_cases i
    · ext j k
      fin_cases j <;> fin_cases k <;>
        simp [A, RingHom.mapMatrix_apply, map_inv₀]
      exact fixed_factor hd he σ
    all_goals exact map_one _
  have hU : factor U ≠ 0 := by
    rw [factor_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hu i).ne_zero
  have hprod : factor (A*U) = 1 := by
    have ha : factor A = (factor U)⁻¹ := by
      conv_lhs => unfold factor
      simp [A,Matrix.det_fin_two]
    rw [factor_mul,ha,inv_mul_cancel₀ hU]
  let u : G' K := ⟨A*U,hprod⟩
  refine ⟨project u,fun σ => ?_⟩
  rw [eq_inv_mul_iff_mul_eq,Orbit.γ_apply,Orbit.G.map_project]
  conv_lhs =>
    rhs
    rw [← Orbit.G.project_repr (c σ)]
  rw [← map_mul]
  refine (project_eq _ _).mpr ⟨d σ, hd σ, fun i => ?_⟩
  change A i * U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (A i * U i)
  rw [mul_assoc,he,Matrix.mul_smul,map_mul,hA]

end TwoMarked.Obstruction

#print axioms TwoMarked.Obstruction.trivial
