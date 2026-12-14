import ECMassBase

/-!
# Distinct order-d subgroups of the torsion

In the rank-two d-torsion use the graphs of all d scalar maps on ℤ/dℤ.
Equality of two graphs tested at the first coordinate 1 forces the
slopes to coincide, even for composite d.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open scoped Classical WeierstrassCurve

variable {d : ℕ} {G : Type} [AddCommGroup G]

theorem slope_subgroups [NeZero d] (e : ZMod d × ZMod d →+ G) (he : Function.Injective e) :
    ∃ J : Fin d ↪ AddSubgroup G, ∀ i, Nat.card (J i) = d := by
  let f (s : ZMod d) : ZMod d →+ G :=
    { toFun := fun x => e (x, s * x)
      map_zero' := by rw [mul_zero]; exact e.map_zero
      map_add' := fun x y => by rw [mul_add]; exact e.map_add (x, s * x) (y, s * y) }
  have hf (s) : Function.Injective (f s) := fun x y h => congrArg Prod.fst (he h)
  have hinj : Function.Injective (fun s => (f s).range) := by
    intro i j h
    change (f i).range = (f j).range at h
    have hmem : f i 1 ∈ (f j).range := by rw [← h]; exact ⟨1, rfl⟩
    obtain ⟨x,hx⟩ := hmem
    have hx' : (x, j*x) = (1, i*1) := he hx
    simpa only [show x = 1 from congrArg Prod.fst hx', mul_one] using
      (congrArg Prod.snd hx').symm
  let k : Fin d ≃ ZMod d := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  refine ⟨⟨fun i => (f (k i)).range, hinj.comp k.injective⟩, fun i => ?_⟩
  change Nat.card ((f (k i)).range) = d
  exact (Nat.card_congr (Equiv.ofInjective _ (hf (k i)))).symm.trans
    ((Nat.card_eq_fintype_card (α := ZMod d)).trans (ZMod.card d))

theorem torsion_subgroups {K : Type} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h : (d : K) ≠ 0) :
    ∃ J : Fin d ↪ AddSubgroup W.toAffine.Point, ∀ i, Nat.card (J i) = d := by
  let _ : NeZero d := ⟨fun hd => h (by simp [hd])⟩
  obtain ⟨e⟩ := W.torsion_addEquiv_prod d h
  exact slope_subgroups ((AddSubgroup.torsionBy W.toAffine.Point (d : ℤ)).subtype.comp
    e.symm.toAddMonoidHom) (Subtype.val_injective.comp e.symm.injective)

#print axioms torsion_subgroups
end PrimeTwists.Elliptic.Mass
