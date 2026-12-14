import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

/-!
# A cusp form with a prescribed almost-everywhere eigensystem

Take the joint eigenspaces of the diamonds and the good Hecke operators
outside a finite set. Each level-raised newform spans a line in one such
space. Strong multiplicity one forces every generator with the prescribed
system to have the original level, hence level-raising factor one.
-/

namespace PrimeTwists.ModularMap
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti HeckeRing.GL2
open scoped MatrixGroups

variable {n : ℕ} [NeZero n]

/-- Matching the diamond character and all but finitely many good
prime eigenvalues of a newform determines the cusp form up to its
first Fourier coefficient. This includes the zero cusp form. -/
theorem multiplicity_away {k : ℤ} (g : Newform n k)
    (F : CuspForm ((Gamma1 n).map (mapGL ℝ)) k)
    (hF : F ∈ cuspFormCharSpace k g.χ) (S : Finset ℕ)
    (hT : ∀ (p : ℕ) (hp : p.Prime) (hpn : p.Coprime n), p ∉ S →
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = g.eigenvalue ⟨p,hp.pos⟩ hpn • F) :
    F = (qExpansion 1 F).coeff 1 • g.toCuspForm := by
  let Pr := {p : ℕ // p.Prime ∧ p.Coprime n ∧ p ∉ S}
  let ι := (ZMod n)ˣ ⊕ Pr
  let T : ι → Module.End ℂ (CuspForm ((Gamma1 n).map (mapGL ℝ)) k) :=
    Sum.elim (diamondOpCuspHom k) (fun p => heckeTCuspNat k p.val (_hn := ⟨p.2.1.ne_zero⟩))
  let a : ι → ℂ := Sum.elim (fun u => (g.χ u : ℂ))
    (fun p => g.eigenvalue ⟨p.val,p.2.1.pos⟩ p.2.2.1)
  let J := fun b : ι → ℂ => ⨅ i, (T i).eigenspace (b i)
  have hJ : F ∈ J a := by
    apply (Submodule.mem_iInf _).mpr
    rintro (u | p) <;> apply Module.End.mem_eigenspace_iff.mpr
    · exact (mem_cuspFormCharSpace_iff k g.χ F).mp hF u
    · exact hT p.val p.2.1 p.2.2.1 p.2.2.2
  have hg : g.toCuspForm ∈ J a := by
    apply (Submodule.mem_iInf _).mpr
    rintro (u | p) <;> apply Module.End.mem_eigenspace_iff.mpr
    · exact (mem_cuspFormCharSpace_iff k g.χ _).mp g.mem_charSpace u
    · exact g.heckeTCuspNat_eq_eigenvalue_smul p.2.1 p.2.2.1
  have hspan : F ∈ (ℂ ∙ g.toCuspForm) ⊔ ⨆ (b : ι → ℂ) (_ : b ≠ a), J b := by
    have htop := (Newform.span_levelRaise_eq_top n k).ge
    refine Submodule.span_le.mpr ?_ (htop (Submodule.mem_top (x := F)))
    rintro _ ⟨M,d,_,_,hd,f,rfl⟩
    have hM : M ∣ n := dvd_of_mul_left_dvd hd
    let b : ι → ℂ := Sum.elim (fun u => (f.χ (ZMod.unitsMap hM u) : ℂ))
      (fun p => f.eigenvalue ⟨p.val,p.2.1.pos⟩ (p.2.2.1.coprime_dvd_right hM))
    by_cases hb : b = a
    · apply Submodule.mem_sup_left
      have hχ : f.χ.comp (ZMod.unitsMap hM) = g.χ :=
        MonoidHom.ext fun u => Units.ext (congrFun hb (Sum.inl u))
      have hχg : g.χ.comp (ZMod.unitsMap (dvd_refl n)) = g.χ := by
        rw [ZMod.unitsMap_self, MonoidHom.comp_id]
      obtain ⟨he,hfg⟩ := f.level_eq_and_coe_eq_of_comp_unitsMap_eq g hM (dvd_refl n) hχ hχg
        (S := S) fun p hp hpN hpS => congrFun hb (Sum.inr ⟨p,hp,hpN,hpS⟩)
      subst M
      have hd1 : d = 1 :=
        (mul_left_eq_self₀.mp (Nat.dvd_antisymm hd (dvd_mul_left _ _))).resolve_right
          (NeZero.ne _)
      subst d
      rw [_root_.CuspForm.levelRaise_one_self, DFunLike.coe_injective hfg]
      exact Submodule.mem_span_singleton_self _
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem b
        (Submodule.mem_iSup_of_mem hb ?_))
      apply (Submodule.mem_iInf _).mpr
      rintro (u | p) <;> apply Module.End.mem_eigenspace_iff.mpr
      · exact (mem_cuspFormCharSpace_iff k _ _).mp
          (TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hd f.χ f.mem_charSpace) u
      · exact f.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hd p.2.1 p.2.2.1
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hspan
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hvJ : v ∈ J a := by
    have h := (J a).sub_mem hJ ((J a).smul_mem c hg)
    rwa [← huv, add_sub_cancel_left] at h
  have hv0 : v = 0 := Submodule.disjoint_def.mp (iSupIndep_iInf_eigenspace T a) v hvJ hv
  rw [hv0, add_zero] at huv
  rw [← huv, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (one_mem_strictPeriods_Gamma1_map n), PowerSeries.coeff_smul, g.isNorm, smul_eq_mul, mul_one]

/-- Weight two, trivial character and eigenvalue agreement above a cutoff. -/
theorem eventual_multiplicity (g : Newform n 2) (hg : g.χ = 1)
    (F : CuspForm ((Gamma1 n).map (mapGL ℝ)) 2)
    (hF : ∀ u : (ZMod n)ˣ, diamondOpCusp 2 u F = F) (B : ℕ)
    (hT : ∀ (p : ℕ) (hp : p.Prime) (hpn : p.Coprime n), B < p →
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F = g.eigenvalue ⟨p,hp.pos⟩ hpn • F) :
    F = (qExpansion 1 F).coeff 1 • g.toCuspForm := by
  refine multiplicity_away g F ?_ (Finset.range (B+1)) ?_
  · rw [hg, mem_cuspFormCharSpace_iff]
    intro u
    rw [diamondOpCuspHom_apply, hF, MonoidHom.one_apply, Units.val_one, one_smul]
  · intro p hp hpn hpS
    rw [Finset.mem_range] at hpS
    exact hT p hp hpn (by omega)

#print axioms multiplicity_away
#print axioms eventual_multiplicity
end PrimeTwists.ModularMap
