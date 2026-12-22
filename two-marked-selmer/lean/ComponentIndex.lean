import ComponentPole

/-! # Cost of a single change of scale

Descend the formal kernel, whose index in the smooth subgroup is bounded by
the number of residue-field pairs plus the point at infinity.
-/

open WeierstrassCurve ValuativeRel
open scoped Classical

noncomputable section

namespace TwoMarked.Component

variable {p : ℕ} [Fact p.Prime]

open IsDiscreteValuationRing

local notation "K" => ℚ_[p]
local notation "v" => valuation K
local notation "O" => Valuation.valuationSubring (valuation ℚ_[p])


open IsLocalRing

private theorem index_dvd {G G' T : Type*} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup T] (H : AddSubgroup G) (S : AddSubgroup G') (F : G ≃+ G')
    (r : H →+ T) (hr : ∀ x : H, r x = 0 → F x ∈ S) :
    S.index ∣ Nat.card r.range * H.index := by
  have hk : r.ker.map H.subtype ≤ S.comap F.toAddMonoidHom := by
    rintro z ⟨x, hx, rfl⟩
    exact hr x hx
  have h := AddSubgroup.index_dvd_of_le hk
  rwa [AddSubgroup.index_comap_of_surjective _ (show Function.Surjective F.toAddMonoidHom
    from F.surjective), AddSubgroup.index_map_subtype, AddSubgroup.index_ker] at h

private def coordinates {F : Type*} [Field F] {E : WeierstrassCurve F} :
    E.toAffine.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

private theorem coordinates_injective {F : Type*} [Field F] (E : WeierstrassCurve F) :
    Function.Injective (coordinates (E := E)) := by
  intro P Q h
  cases P <;> cases Q <;> simp [coordinates] at h <;> first | rfl | obtain ⟨rfl,rfl⟩ := h; rfl

private theorem range_bounds {G : Type*} [AddCommGroup G]
    {E : WeierstrassCurve (ResidueField O)}
    (r : G →+ E.toAffine.Point) :
    0 < Nat.card r.range ∧ Nat.card r.range ≤ p^2 + 1 := by
  have : Finite (ResidueField O) := inferInstanceAs (Finite 𝓀[K])
  let f : r.range → Option (ResidueField O × ResidueField O) := fun P => coordinates P.val
  have hf : Function.Injective f := (coordinates_injective E).comp Subtype.val_injective
  have : Finite r.range := Finite.of_injective f hf
  refine ⟨Nat.card_pos, (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)⟩
  have hc : Nat.card (ResidueField O) = p := Padic.natCard_residueField p
  let := Fintype.ofFinite (ResidueField O)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
    ← Nat.card_eq_fintype_card, hc, sq]

/-- At most p²+1 extra classes are needed to descend a single scale step.
The classes correspond to the image of reduction on the smooth subgroup. -/
theorem index_one_step {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    {U : Kˣ} [WeierstrassCurve.IsIntegral O (homothety U • W)]
    {u : O} (hu : algebraMap O K u = U) (hu' : Irreducible u)
    (hpos : 0 < (Affine.nonsingularReduction v (homothety U • W).toAffine).index) :
    let n := (Affine.nonsingularReduction v W.toAffine).index
    0 < n ∧ n ≤ (p^2 + 1) * (Affine.nonsingularReduction v (homothety U • W).toAffine).index := by
  let r := Affine.nonsingularReductionHom v (homothety U • W).toAffine
  have hd := index_dvd (Affine.nonsingularReduction v (homothety U • W).toAffine)
    (Affine.nonsingularReduction v W.toAffine)
    (Affine.Point.addEquivVariableChange W (homothety U)) r
    (fun P h => smooth_of_kernel hu hu' _ ((Affine.nonsingularReductionHom_eq_zero_iff v P).mp h))
  obtain ⟨hr, hr'⟩ := range_bounds r
  have h := Nat.mul_pos hr hpos
  exact ⟨Nat.pos_of_dvd_of_pos hd h, (Nat.le_of_dvd h hd).trans (Nat.mul_le_mul_right _ hr')⟩

theorem index_integral_change {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    (D : VariableChange O) :
    (Affine.nonsingularReduction v (D.baseChange K • W).toAffine).index =
      (Affine.nonsingularReduction v W.toAffine).index := by
  let F := Affine.Point.addEquivVariableChange W (D.baseChange K)
  have h : Affine.nonsingularReduction v (D.baseChange K • W).toAffine =
      (Affine.nonsingularReduction v W.toAffine).comap F.toAddMonoidHom := by
    ext
    exact (Affine.equivVariableChange_mem_nonsingularReduction_iff v D).symm
  rw [h]
  exact AddSubgroup.index_comap_of_surjective _ F.surjective

end TwoMarked.Component
