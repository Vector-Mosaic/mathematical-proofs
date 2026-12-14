import ECReductions

/-!
# The prime-order subspace of an isogeny kernel

Two independent points of order r span the full geometric r-torsion.
These statements use the actual point maps and include r = 2.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable [IsAlgClosed K] {r : ℕ} [hr : Fact r.Prime]

private theorem two_killed {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod r) M] [Module (ZMod r) N] (b : Module.Basis (Fin 2) (ZMod r) M)
    (f : M →ₗ[ZMod r] N) (x y : M) (hx : x ≠ 0) (hm : ¬ ∃ m : ℤ, y = m • x)
    (hf : f x = 0) (hf' : f y = 0) : f = 0 := by
  have hli : LinearIndependent (ZMod r) ![y,x] := by
    rw [linearIndependent_fin2]
    refine ⟨hx, ?_⟩
    intro a he
    change a • x = y at he
    obtain ⟨m,hm'⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod r)) a
    change (m : ZMod r) = a at hm'
    rw [← hm', Int.cast_smul_eq_zsmul] at he
    exact hm ⟨m,he.symm⟩
  apply LinearMap.ext_on_range (hli.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis b).symm)
  intro i
  fin_cases i
  · exact hf'
  · exact hf

private theorem killed_torsion {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Module (ZMod r) (AddSubgroup.torsionBy G (r : ℤ))]
    [Module (ZMod r) (AddSubgroup.torsionBy H (r : ℤ))]
    (b : Module.Basis (Fin 2) (ZMod r) (AddSubgroup.torsionBy G (r : ℤ)))
    (f : G →+ H) (T U : G) (ht : addOrderOf T = r) (hu : (r : ℤ) • U = 0)
    (hm : ¬ ∃ m : ℤ, U = m • T) (hf : f T = 0) (hf' : f U = 0)
    (Z : G) (hz : (r : ℤ) • Z = 0) : f Z = 0 := by
  let x : AddSubgroup.torsionBy G (r : ℤ) := ⟨T, by
    change (r : ℤ) • T = 0
    rw [← ht,natCast_zsmul,addOrderOf_nsmul_eq_zero]⟩
  let y : AddSubgroup.torsionBy G (r : ℤ) := ⟨U,hu⟩
  have hx : x ≠ 0 := by
    intro hx
    have hT : T = 0 := congrArg Subtype.val hx
    rw [hT, addOrderOf_zero] at ht
    exact hr.out.ne_one ht.symm
  have hn : ¬ ∃ m : ℤ, y = m • x := by
    rintro ⟨m,he⟩
    exact hm ⟨m,congrArg Subtype.val he⟩
  let g := AddMonoidHom.toZModLinearMap r (M := AddSubgroup.torsionBy G (r : ℤ))
    (M₁ := AddSubgroup.torsionBy H (r : ℤ))
    (torsionByMap (r : ℤ) f.toIntLinearMap).toAddMonoidHom
  have heq := two_killed b g x y hx hn (Subtype.ext hf) (Subtype.ext hf')
  exact congrArg Subtype.val (DFunLike.congr_fun heq ⟨Z,hz⟩)

theorem tor_span (h : (r : K) ≠ 0) (f : Hom W.toAffine V.toAffine)
    (T U : W.toAffine.Point) (ht : addOrderOf T = r) (hu : (r : ℤ) • U = 0)
    (hm : ¬ ∃ m : ℤ, U = m • T) (hf : f.pointMap T = 0) (hf' : f.pointMap U = 0)
    (Z : W.toAffine.Point) (hz : (r : ℤ) • Z = 0) : f.pointMap Z = 0 := by
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy W.toAffine r h
  rw [← Hom.pointMapHom_apply] at hf hf' ⊢
  exact killed_torsion b f.pointMapHom T U ht hu hm hf hf' Z hz

omit [IsAlgClosed K] in
theorem scalar_point (f : Endo W) (m : ℤ) (T : W.toAffine.Point) :
    (f - (m : Endo W)).pointMap T = 0 ↔ f.pointMap T = m • T := by
  rw [Hom.sub_pointMap,sub_eq_zero,← zsmul_one m,Hom.zsmul_pointMap,Hom.one_def,
    Hom.id_pointMap]

omit [IsAlgClosed K] in
theorem tor_quotient (a : 𝓞 F.K →+* Endo W) (T : W.toAffine.Point)
    (ht : addOrderOf T = r) (m : ℤ) (hm : (a F.theta).pointMap T = m • T) :
    ∃ q : 𝓞 F.K →+* ZMod r, q F.theta = m := by
  have h : ∀ z, a z ∈ level T := by
    intro z
    obtain ⟨x,rfl⟩ := F.order.symm.surjective z
    rw [← x.re_smul_add_im_smul, map_add, map_zsmul, map_zsmul, map_one, map_add,
      map_zsmul, map_zsmul, map_one]
    exact (level T).add_mem ((level T).zsmul_mem (level T).one_mem _)
      ((level T).zsmul_mem ((level_mem T _).mpr ⟨m,hm⟩) _)
  let b := a.codRestrict (level T) h
  exact ⟨(scalar T ht).comp b,(scalar_eq_iff T ht (b F.theta) m).mpr hm⟩

theorem norm_ker (q : 𝓞 F.K →+* ZMod r) : Ideal.absNorm (RingHom.ker q) = r := by
  have hs : Function.Surjective q := fun a =>
    ⟨a.val, by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv).trans
    (by rw [Nat.card_eq_fintype_card, ZMod.card])

#print axioms tor_span
#print axioms norm_ker
end PrimeTwists.Elliptic
