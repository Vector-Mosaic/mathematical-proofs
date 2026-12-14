import FTBase
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted

/-!
# The standard marked curve in the parameter of width n

The curve coefficients use level-one forms at the common period n.
Division by n yields the weight-two and weight-three Eisenstein series
for the indicated residue class. The coordinates agree also at the
origin by the convention for lattice arguments of ℘ and its derivative.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Complex UpperHalfPlane WeierstrassCurve.Affine
open CongruenceSubgroup ModularForm TauCeti.EisensteinSeries
open scoped Classical UpperHalfPlane WeierstrassCurve Real Topology MatrixGroups

private theorem modular_exp {n : ℕ} (hn : n ≠ 0) {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} (f : ModularForm Γ k) (hΓ : (n : ℝ) ∈ Γ.strictPeriods) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ τ : ℍ,
      r (Function.Periodic.qParam (n : ℝ) (τ : ℂ)) = f τ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact ⟨cuspFunction n f, ModularFormClass.analyticAt_cuspFunction_zero f hp hΓ,
    fun τ => SlashInvariantFormClass.eq_cuspFunction f τ hΓ hp.ne'⟩

private theorem mark_coordinates (L : PeriodPair) (z : ℂ) :
    (L.weierstrassPoint z).xCoord = L.weierstrassP z ∧
    (L.weierstrassPoint z).yCoord = L.derivWeierstrassP z / 2 := by
  by_cases h : z ∈ L.lattice
  · have hx : L.weierstrassP z = 0 := L.weierstrassP_coe ⟨z, h⟩
    have hy : L.derivWeierstrassP z = 0 := L.derivWeierstrassP_coe ⟨z, h⟩
    rw [L.weierstrassPoint_of_mem h, Point.xCoord_zero, Point.yCoord_zero, hx, hy, zero_div]
    exact ⟨rfl, rfl⟩
  rw [L.weierstrassPoint_of_notMem h, Point.xCoord_some, Point.yCoord_some]
  exact ⟨rfl, rfl⟩

/-- Replace an integral pair by its canonical residues, accounting for
the lattice translation before evaluating the weight-two form. -/
private theorem abscissa {n : ℕ} [NeZero n] (b : Fin 2 → ℤ) (τ : ℍ) :
    τ.periodPair.weierstrassP (((b 0 : ℂ) * τ + b 1) / n) =
      (n : ℂ) ^ 2 * weightedG2MF (Pi.single (((↑) : ℤ → ZMod n) ∘ b) 1) τ := by
  let r := ((↑) : ℤ → ZMod n) ∘ b
  let c : Fin 2 → ℤ := fun i => b i - (r i).val
  have hc : ((↑) : ℤ → ZMod n) ∘ c = 0 := by
    ext i
    simp [c, r]
  have hl := div_mem_lattice_periodPair_of_intCast_comp_eq_zero τ hc
  have he : ((b 0 : ℂ) * τ + b 1) / n =
      ((r 0).val * (τ : ℂ) + (r 1).val) / n + ((c 0 : ℂ) * τ + c 1) / n := by
    unfold c
    push_cast
    ring
  rw [coe_weightedG2MF, weightedG2_single_apply,
    mul_inv_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))), he]
  exact τ.periodPair.weierstrassP_add_coe _ ⟨_, hl⟩

/-- A single analytic germ at zero supplies all seven coordinates of
the marked Weierstrass equation, for every integral pair and n > 0. -/
theorem tuple_exp {n : ℕ} (hn : n ≠ 0) (a b : ℤ) :
    ∃ r : ℂ → Fin 7 → ℂ, AnalyticAt ℂ r 0 ∧ ∀ τ : ℍ,
      r (Function.Periodic.qParam (n : ℝ) (τ : ℂ)) =
        tuple τ.periodPair.ellipticLatticeModel
          (τ.periodPair.weierstrassPoint (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (n : ℂ))) := by
  let : NeZero n := ⟨hn⟩
  have h₁ : (n : ℝ) ∈
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range.strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨n, by simp⟩
  have h₂ : (n : ℝ) ∈ ((CongruenceSubgroup.Gamma n).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  let c : Fin 2 → ℤ := ![a, b]
  let w : (Fin 2 → ZMod n) → ℂ := Pi.single (((↑) : ℤ → ZMod n) ∘ c) (1 : ℂ)
  obtain ⟨f₄, h₄, e₄⟩ := modular_exp hn E₄ h₁
  obtain ⟨f₆, h₆, e₆⟩ := modular_exp hn E₆ h₁
  obtain ⟨x, hx, ex⟩ := modular_exp hn (weightedG2MF w) h₂
  obtain ⟨y, hy, ey⟩ := modular_exp hn (weightedEisensteinSeriesMF w (le_refl 3)) h₂
  let r (q : ℂ) : Fin 7 → ℂ := ![0, 0, 0, -((4 * π ^ 4 / 3 * f₄ q) / 4),
    -((8 * π ^ 6 / 27 * f₆ q) / 4), (n : ℂ)^2 * x q, -2 * (n : ℂ)^3 * y q / 2]
  refine ⟨r, (analyticAt_pi_iff (f := fun i q => r q i)).mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact ((analyticAt_const (v := (4 * π ^ 4 / 3 : ℂ)) |>.mul h₄).div_const (c := 4)).neg
    · exact ((analyticAt_const (v := (8 * π ^ 6 / 27 : ℂ)) |>.mul h₆).div_const (c := 4)).neg
    · exact (analyticAt_const (v := (n : ℂ)^2)).mul hx
    · exact ((analyticAt_const (v := -2 * (n : ℂ)^3)).mul hy).div_const (c := 2)
  intro τ
  unfold r tuple coords
  rw [e₄, e₆, ex, ey, PeriodPair.ellipticLatticeModel_a₄, PeriodPair.ellipticLatticeModel_a₆,
    g₂_periodPair, g₃_periodPair, (mark_coordinates _ _).1, (mark_coordinates _ _).2]
  have hX := abscissa (n := n) c τ
  have hY := derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries (N := n) c τ
  change τ.periodPair.weierstrassP (((a : ℂ) * τ + b) / n) =
    (n : ℂ)^2 * weightedG2MF w τ at hX
  change τ.periodPair.derivWeierstrassP (((a : ℂ) * τ + b) / n) =
    -2 * (n : ℂ)^3 * weightedEisensteinSeriesMF w (le_refl 3) τ at hY
  rw [hX, hY]
  rfl

#print axioms tuple_exp

end PrimeTwists.ModularMap
