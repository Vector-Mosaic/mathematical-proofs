module

public import PrimeTwists.Cuspidal
public import PrimeTwists.Eisenstein
public import PrimeTwists.EisensteinRep
public import PrimeTwists.RowTransfer
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all Mathlib.NumberTheory.ModularForms.Basic

@[expose] public section

/-!
# Genuine modular forms to simultaneous integral representations

The only representation-theoretic hypothesis here concerns normalized
cuspidal newforms at their own levels. In particular it is not required
for a collection of arbitrary Fourier coefficients.
-/

namespace PrimeTwists
open UpperHalfPlane HeckeRing.GL2 TauCeti ComplexAdic

/-- The part of the attached-representation theorem used at weight two.
The representation may depend on the eigenform. Its coefficients are
viewed in the integral ring of the 2-adic complex numbers. -/
def NewformInput (ι : ℂ →+* B) : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2),
    ∃ ρ : GQ →* Matrix (Fin 2) (Fin 2) R, (∀ i j, Continuous (fun s => ρ s i j)) ∧
      ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ∀ h : p.Coprime M,
        ((ρ (frob p)).trace : B) = ι (g.eigenvalue ⟨p,hp.pos⟩ h) ∧
        ((ρ (frob p)).det : B) = ι (p * (g.χ (ZMod.unitOfCoprime p h) : ℂ))

variable {ι : ℂ →+* B} {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}

theorem IsCuspidalTrace.attached {t : ℕ → ℂ} (h : IsCuspidalTrace χ t)
    (hι : NewformInput ι) (h₂ : 2 ∣ N) : Attached ι χ t := by
  obtain ⟨M, inst, hdiv, g, rfl, ht⟩ := h
  obtain ⟨ρ, hc, hf⟩ := hι M g
  refine ⟨ρ, hc, ?_⟩
  intro p hp h
  have hp2 : p ≠ 2 := fun e => hp.coprime_iff_not_dvd.mp h (e.symm ▸ h₂)
  rw [MonoidHom.comp_apply, ZMod.unitsMap_unitOfCoprime, ← ht p hp h]
  exact hf p hp hp2 (h.of_dvd_right hdiv)

variable [NeZero N]

/-- The two subspaces are added before evaluating any coefficient. Thus
the same finite list of rows works at every positive index. -/
theorem modular_rows (hι : NewformInput ι) (h₂ : 2 ∣ N)
    (W : modFormCharSpace 2 χ) :
    ∃ (r : ℕ) (F t : Fin r → ℕ → ℂ),
      (∀ i, IsHeckeRow χ (F i) (t i) ∧ Attached ι χ (t i)) ∧
      ∀ n : ℕ, n ≠ 0 → (qExpansion 1 W.val).coeff n = ∑ i, F i n := by
  classical
  have hm : W ∈ weightTwoEisensteinSubspace χ ⊔ (cuspToModFormCharSpace 2 χ).range := by
    rw [(isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace χ).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨Y, hY, _, ⟨Z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨r, F, t, hF, hf⟩ := eisenstein_rows Y hY
  obtain ⟨s, G, u, hG, hg⟩ := cuspidal_rows Z
  let e := (Fintype.equivFin (Fin r ⊕ Fin s)).symm
  refine ⟨_, (Sum.elim F G) ∘ e, (Sum.elim t u) ∘ e, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    rcases (e i) with a | b
    · exact ⟨(hF a).1, (hF a).2.attached ι h₂⟩
    · exact ⟨(hG b).1, (hG b).2.attached hι h₂⟩
  · intro n hn
    have hsum := Equiv.sum_comp e (fun i => Sum.elim F G i n)
    rw [Fintype.sum_sum_type] at hsum
    simp only [Function.comp_apply, hsum, Sum.elim_inl, Sum.elim_inr]
    rw [← hf n hn, ← hg n hn]
    let L := TauCeti.ModularForm.qExpansionLinearMap one_pos
      (one_mem_strictPeriods_Gamma1_map N) 2
    have ha := ((PowerSeries.coeff n).comp L).map_add Y.val (cuspToModFormCharSpace 2 χ Z).val
    simp only [L, LinearMap.comp_apply, TauCeti.ModularForm.qExpansionLinearMap_apply,
      coe_cuspToModFormCharSpace] at ha
    exact ha

/-- A character-space modular form with the prescribed product coefficients
has the spectral expansion for the strict threshold argument. -/
theorem modular_expansion {H : Type*} [CommGroup H] {D : Prescription GQ H}
    (hι : NewformInput ι) (hf : D.frob = frob) {A e f : ℕ} (hA : 0 < A)
    (hAM : A ∣ D.M ^ e) (hNM : N ∣ D.M ^ f) (h₂ : 2 ∣ N)
    (W : modFormCharSpace 2 χ) (F : ℕ → B)
    (hc : ∀ n, D.allowed n → thetaMix D.M F n = ι ((qExpansion 1 W.val).coeff (A*n))) :
    HasExpansion R D F := by
  obtain ⟨_, W', t, h, hw⟩ := modular_rows hι h₂ W
  refine hasExpansion_of_rows hf hA hAM hNM ι χ W' t (fun i => (h i).1) (fun i => (h i).2) ?_
  intro n hn
  rw [hc n hn, hw _ (mul_ne_zero hA.ne' (D.pos n hn).ne')]

#print axioms IsCuspidalTrace.attached
#print axioms modular_rows
#print axioms modular_expansion
end PrimeTwists
