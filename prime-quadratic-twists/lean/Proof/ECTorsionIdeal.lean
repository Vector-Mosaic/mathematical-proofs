import ECTorsionSpan
import ECNonscalar

/-!
# A nontrivial ideal with torsion inside the kernel

Take a point T of prime order r in the kernel. If θT is outside its
line, the whole r-torsion lies in the kernel. Otherwise the action on
T defines a quotient of norm r. Even when r ramifies, its simultaneous
kernel is just that line, since θ cannot be scalar on all r-torsion.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable [IsAlgClosed K] {r : ℕ} [hr : Fact r.Prime]
open scoped nonZeroDivisors

theorem ideal_step (a : 𝓞 F.K →+* Endo W) (hc : 0 < F.c)
    (hd : Squarefree (1 - 4*F.c)) (h : (r : K) ≠ 0)
    (f : Hom W.toAffine V.toAffine) (T : W.toAffine.Point)
    (ht : addOrderOf T = r) (hf : f.pointMap T = 0)
    (hθ : f.pointMap ((a F.theta).pointMap T) = 0) :
    ∃ I : F.A, (Ideal.absNorm I.val = r ∨ Ideal.absNorm I.val = r^2) ∧
      ∀ U : W.toAffine.Point, (∀ z ∈ I.val, (a z).pointMap U = 0) → f.pointMap U = 0 := by
  have hr0 : (r : ℤ) • T = 0 := by
    rw [← ht,natCast_zsmul,addOrderOf_nsmul_eq_zero]
  have ha (U : W.toAffine.Point) : (a (r : 𝓞 F.K)).pointMap U = (r : ℤ) • U := by
    rw [map_natCast, ← nsmul_one, Hom.nsmul_pointMap, Hom.one_def, Hom.id_pointMap,
      natCast_zsmul]
  by_cases eig : ∃ m : ℤ, (a F.theta).pointMap T = m • T
  · obtain ⟨m,hm⟩ := eig
    obtain ⟨q,hq⟩ := tor_quotient (F := F) a T ht m hm
    have hn := norm_ker (F := F) q
    have hi := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (by rw [hn]; exact hr.out.pos : 0 < Ideal.absNorm
      (RingHom.ker q))
    refine ⟨⟨RingHom.ker q,hi⟩, Or.inl hn,?_⟩
    intro U hu
    have hur : (r : ℤ) • U = 0 := (ha U).symm.trans
      (hu _ (show (r : 𝓞 F.K) ∈ RingHom.ker q from RingHom.mem_ker.mpr
        ((map_natCast q r).trans (ZMod.natCast_self r))))
    have hue := hu (F.theta - m) (RingHom.mem_ker.mpr (by rw [map_sub,hq,map_intCast,sub_self]))
    rw [map_sub,map_intCast] at hue
    by_cases hmul : ∃ k : ℤ, U = k • T
    · obtain ⟨k,hk⟩ := hmul
      rw [hk,Hom.pointMap_zsmul,hf,smul_zero]
    obtain ⟨Z,hZ,hz⟩ := nonscalar a hc hd h m
    have hh := tor_span h (a F.theta - (m : Endo W)) T U ht hur hmul ((scalar_point _ _ _).mpr hm)
      hue Z hZ
    exact (hz ((scalar_point _ _ _).mp hh)).elim
  · have hn : Ideal.absNorm (Ideal.span {(r : 𝓞 F.K)}) = r^2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, F.dim]
    have hi := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (by
      rw [hn]
      exact pow_pos hr.out.pos _)
    refine ⟨⟨Ideal.span {(r : 𝓞 F.K)},hi⟩,Or.inr hn,?_⟩
    intro U hu
    exact tor_span h f T _ ht (by rw [← Hom.pointMap_zsmul,hr0,Hom.pointMap_zero])
      eig hf hθ U ((ha U).symm.trans (hu _ (Ideal.subset_span (by simp))))

#print axioms ideal_step
end PrimeTwists.Elliptic
