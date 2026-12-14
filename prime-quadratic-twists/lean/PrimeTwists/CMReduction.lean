module

public import PrimeTwists.Lifting

@[expose] public section

/-!
# Assembling the geometric data

Place the local systems on one fixed set of lattices, turn the
unordered correspondence into all orientation labels and preserve
the original seed as an equality of geometric points.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve OrderTate
open OrientationCube CMWindow

set_option maxHeartbeats 1200000

variable {C : CMCollection} {N : ShortCurve → ℕ}

theorem ReductionInput.geometric (h : ReductionInput N C) : CMInput N C where
  seed := h.seed
  lifts := by
    intro B δ d hd Y hY
    obtain ⟨k,hk,hk'⟩ := h.lift B δ d hd Y hY
    refine ⟨k,hk,?_⟩
    intro p hp s hpk hpn hp3 H hH D ε W n₀ he
    obtain ⟨M,hM⟩ := hk' p s hpk hpn hp3
    obtain ⟨ρ,hρ,hρ'⟩ := exists_basis s.field (W.nonsquare n₀.property.1)
    let b : TangentBasis p s.field := ⟨by omega,ρ,hρ,hρ'⟩
    obtain ⟨Y',hC,hcm,hseed⟩ := hM.choose_points W b n₀ he hY
    let Z : Geometry D δ (fun m => (ε : ℤ) * m.val) s (Level.width (N B))
        (Int.squarefree_natAbs.mpr (W.pair n₀).fixed) W.fixed :=
      { m := Level.moduli (N B) p
        W := M.shell W b
        index := fun _ => Equiv.refl _
        hr := fun _ _ => rfl
        L := M.lattices W b n₀
        S := M.sign D
        compatible := by
          intro m i x j j' heq
          change j = j' at heq
          subst j'
          exact SignData.Isometric.same rfl rfl
        Y := Y'
        cm := fun m β => (hcm m β).some }
    exact ⟨Z,hC,hseed⟩

#print axioms ReductionInput.geometric
end PrimeTwists
