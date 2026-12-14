import ECBase

/-!
# A Weil pairing frame with a prescribed value

All curves over the same residue field can use one nonzero value of the
Weil pairing. Rescaling the second vector of a torsion basis realizes it.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Orientations OrderTate
open scoped Classical WeierstrassCurve

variable {F : Type} [Field F] [IsAlgClosed F] {r : ℕ} [Fact r.Prime]

private theorem card_roots (hr : (r : F) ≠ 0) :
    Nat.card (Additive (rootsOfUnity r F)) = r := by
  let : NeZero (r : F) := ⟨hr⟩
  exact (Nat.card_congr Additive.toMul).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity F r)

theorem primitive (hr : (r : F) ≠ 0) : ∃ u : Additive (rootsOfUnity r F), u ≠ 0 := by
  have : Nontrivial (Additive (rootsOfUnity r F)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_roots hr]; exact (Fact.out : r.Prime).one_lt)
  exact exists_ne 0

variable [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]

theorem frame_normalized (hr : (r : F) ≠ 0) (u : Additive (rootsOfUnity r F)) (hu : u ≠ 0) :
    ∃ e : Frame W r, Normalized W hr u e := by
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy W r hr
  let ω := Isogeny.weilPairingBilin W r hr
  have halt : ω.IsAlt := Isogeny.isAlt_weilPairingBilin W r hr
  have hsep : ω.SeparatingLeft := Isogeny.separatingLeft_weilPairingBilin W r hr
  let f : ZMod r → Additive (rootsOfUnity r F) := fun a => a • ω (b 0) (b 1)
  have hf : Function.Injective f := by
    intro a c h
    apply sub_eq_zero.mp
    apply halt.eq_zero_of_smul_apply_basis_eq_zero b hsep
    rw [sub_smul]
    exact sub_eq_zero.mpr h
  let : Fintype (Additive (rootsOfUnity r F)) := Fintype.ofFinite _
  have hcard : Fintype.card (ZMod r) = Fintype.card (Additive (rootsOfUnity r F)) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, card_roots hr]
  obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).2 u
  have hne : a ≠ 0 := by
    rintro rfl
    exact hu (ha.symm.trans (zero_smul _ _))
  let c := b.unitsSMul ![1, Units.mk0 a hne]
  have hc : ω (c 0) (c 1) = u := by
    simpa only [c, Module.Basis.unitsSMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, Units.smul_def, Units.val_mk0, map_smul] using ha
  refine ⟨c.equivFun.symm, ?_⟩
  intro x y
  change ω (c.equivFun.symm x) (c.equivFun.symm y) = form r x y • u
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, halt.apply_smul_add_smul, hc, form_apply]

#print axioms frame_normalized
#print axioms primitive
end PrimeTwists.Elliptic
