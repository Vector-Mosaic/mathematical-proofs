module

public import PrimeTwists.RankinNewform
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

@[expose] public section

/-!
# Modularity without an assumed root number

Take only a normalized weight-two newform with trivial character and
matching coefficients at every positive index. Its Fricke eigenvalue
produces the sign. The sign is characterized by the functional equation
of the actual elliptic Dirichlet series.
-/

noncomputable section
namespace PrimeTwists
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti

def EllipticModularity (N : ShortCurve → ℕ) : Prop :=
  ∀ E : ShortCurve, ∃ (_ : NeZero (N E)) (g : Newform (N E) 2),
    g.χ = 1 ∧ ∀ n : ℕ, n ≠ 0 → (qExpansion 1 g.toCuspForm).coeff n = (E.model.LFunction n : ℂ)

variable {N : ShortCurve → ℕ}

theorem EllipticModularity.signs (h : EllipticModularity N) :
    ∃ w : ShortCurve → ℤˣ, ClassicalModularity N w := by
  choose hN g hg hq using h
  have he (E : ShortCurve) : ∃ s : ℤˣ, normalizedFrickeOperatorCusp 2 (g E).toCuspForm =
      (-((s : ℤ) : ℂ)) • (g E).toCuspForm := by
    obtain ⟨ε, hs, hf⟩ := (g E).exists_normalizedFrickeOperatorCusp_eq_smul (hg E)
    rcases hs with rfl | rfl
    · exact ⟨-1, by simpa using hf⟩
    · exact ⟨1, by simpa using hf⟩
  choose w hw using he
  exact ⟨w, fun E => ⟨hN E, g E, hg E, hq E, hw E⟩⟩

/-- An intrinsic formulation with neither a chosen sign function nor a
chosen analytic continuation. -/
def HasRootNumber (E : ShortCurve) (N : ℕ) (s : ℤˣ) : Prop :=
  ∃ f, Continues E f ∧ FunctionalEquation f N s

theorem ClassicalModularity.root_iff {w : ShortCurve → ℤˣ}
    (h : ClassicalModularity N w) (E : ShortCurve) (s : ℤˣ) :
    HasRootNumber E (N E) s ↔ w E = s := by
  obtain ⟨hN, g, _, hq, hw⟩ := h.modular E
  have hf := continues_of_modular_coefficients g E hq
  have he := functionalEquation_of_fricke g hw
  constructor
  · rintro ⟨f, hg, hs⟩
    rw [← hf.unique hg] at hs
    apply he.sign_unique hs hf.1
    apply CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero g _ (n := 1)
    simp [hq 1 one_ne_zero]
  · rintro rfl
    exact ⟨_,hf,he⟩

#print axioms EllipticModularity.signs
#print axioms ClassicalModularity.root_iff
end PrimeTwists
