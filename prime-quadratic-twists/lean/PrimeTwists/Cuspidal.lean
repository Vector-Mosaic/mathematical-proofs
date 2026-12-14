module

public import PrimeTwists.Rows
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

@[expose] public section

/-!
# Weight-two cuspidal rows with fixed character

First isolate the correct character inside the span of all degeneracy images.
Each image has the good eigenvalues of its normalized newform. The scalar
in the expansion of the original cusp form stays in the Fourier coefficients
of the image, even when its first coefficient is zero.
-/

namespace PrimeTwists

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti
open scoped MatrixGroups

/-- The good prime values are those of a normalized weight-two newform whose
nebentypus induces the fixed character at the raised level. -/
def IsCuspidalTrace {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) (t : ℕ → ℂ) : Prop :=
  ∃ (M : ℕ) (_ : NeZero M) (hM : M ∣ N) (g : Newform M 2),
    g.χ.comp (ZMod.unitsMap hM) = χ ∧
    ∀ (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N),
      g.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM) = t p

variable {N : ℕ} [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}

private abbrev Cusp (N : ℕ) := CuspForm ((Gamma1 N).map (mapGL ℝ)) 2

private def generators (χ : (ZMod N)ˣ →* ℂˣ) : Set (Cusp N) :=
  {G | G ∈ cuspFormCharSpace 2 χ ∧ ∃ t, IsCuspidalTrace χ t ∧
    ∀ (p : ℕ) (hp : p.Prime), p.Coprime N →
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) G = t p • G}

/-- Project the spanning theorem to one character. A translate with a
different induced character contributes only to the complementary sum. -/
private theorem mem_generator_span (W : cuspFormCharSpace 2 χ) :
    W.val ∈ Submodule.span ℂ (generators χ) := by
  let V := Submodule.span ℂ (generators χ)
  let U := ⨆ (ψ : (ZMod N)ˣ →* ℂˣ) (_ : ψ ≠ χ), cuspFormCharSpace 2 ψ
  have hV : V ≤ cuspFormCharSpace 2 χ := Submodule.span_le.mpr fun _ h => h.1
  have htop : (⊤ : Submodule ℂ (Cusp N)) ≤ V ⊔ U := by
    refine (Newform.span_levelRaise_eq_top N 2).ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨M, d, _, _, h, g, rfl⟩
    have hM : M ∣ N := dvd_of_mul_left_dvd h
    have hg := CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h g.χ g.mem_charSpace
    by_cases hχ : g.χ.comp (ZMod.unitsMap hM) = χ
    · rw [hχ] at hg
      let t := fun n => (qExpansion 1 g.toCuspForm).coeff n
      have ht (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N) :
          g.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM) = t p :=
        (g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM)).symm
      refine Submodule.mem_sup_left (Submodule.subset_span
        ⟨hg, t, ⟨M, inferInstance, hM, g, hχ, ht⟩, ?_⟩)
      intro p hp hpN
      rw [g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul h hp hpN, ht p hp hpN]
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem hχ hg))
  have hsum : W.val ∈ V ⊔ U := htop Submodule.mem_top
  obtain ⟨v, hv, u, hu, he⟩ := Submodule.mem_sup.mp hsum
  have huχ : u ∈ cuspFormCharSpace 2 χ := by
    have h := Submodule.sub_mem _ W.property (hV hv)
    rwa [← he, add_sub_cancel_left] at h
  have hu0 : u = 0 := (Submodule.disjoint_def.mp
    (iSupIndep_def.mp (iSupIndep_cuspFormCharSpace 2) χ)) u huχ hu
  rw [hu0, add_zero] at he
  exact he ▸ hv

/-- Scale the eigenvector before taking its coefficients. The recurrence
continues to hold when the prime divides the coefficient index. -/
private theorem scaled_generator_row {G : Cusp N} (hG : G ∈ generators χ) (z : ℂ) :
    ∃ t : ℕ → ℂ,
      IsHeckeRow χ (fun n => (qExpansion 1 (z • G : Cusp N)).coeff n) t ∧
      IsCuspidalTrace χ t := by
  obtain ⟨hχ, t, ht, hT⟩ := hG
  refine ⟨t, ?_, ht⟩
  intro p hp hpN n _
  have he : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (z • G) = t p • z • G := by
    rw [map_smul, hT p hp hpN, smul_comm]
  have hc := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN
    ((cuspFormCharSpace 2 χ).smul_mem z hχ) (t p)).mp he n
  rw [show (2 : ℤ) - 1 = 1 by decide, zpow_one, mul_comm (χ (ZMod.unitOfCoprime p hpN) : ℂ)
    (p : ℂ)] at hc
  exact hc

/-- The cuspidal coefficient decomposition for the prime transfer. All rows
have the same raised character. One fixed finite family works for every index. -/
theorem cuspidal_rows (W : cuspFormCharSpace 2 χ) :
    ∃ (r : ℕ) (F t : Fin r → ℕ → ℂ),
      (∀ i, IsHeckeRow χ (F i) (t i) ∧ IsCuspidalTrace χ (t i)) ∧
      ∀ n : ℕ, n ≠ 0 → (qExpansion 1 W.val).coeff n = ∑ i, F i n := by
  obtain ⟨c, S, hS, _, hW⟩ :=
    Submodule.mem_span_iff_exists_finset_subset.mp (mem_generator_span W)
  let e := (Fintype.equivFin S).symm
  let G := fun i => c (e i).val • (e i).val
  have hsum : ∑ i, G i = W.val := by
    calc
      _ = ∑ a : S, c a.val • a.val := Equiv.sum_comp e (fun a => c a.val • a.val)
      _ = _ := (S.sum_coe_sort (fun a => c a • a)).trans hW
  have rows (i : Fin (Fintype.card S)) :
      ∃ t : ℕ → ℂ, IsHeckeRow χ (fun n => (qExpansion 1 (G i)).coeff n) t ∧
        IsCuspidalTrace χ t :=
    scaled_generator_row (G := (e i).val) (hS (e i).property) (c (e i).val)
  choose t ht using rows
  refine ⟨_, fun i n => (qExpansion 1 (G i)).coeff n, t, ht, ?_⟩
  intro n _
  have hs := congrArg
    (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) 2 n) hsum
  rw [map_sum] at hs
  simpa only [CuspForm.qExpansionCoeffₗ_apply] using hs.symm

#print axioms cuspidal_rows

end PrimeTwists
