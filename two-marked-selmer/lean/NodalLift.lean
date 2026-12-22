import NodalLiftNormal
import GlueTranslate
import QuarticGapNodal

/-! # Exact local multiplicity at ordinary nodes

The input consists entirely of residue-field data except for nonvanishing
of the characteristic-zero discriminant. Lift the flag and center the
tensor. All integralizing cosets are right translates of simultaneous
diagonal steps, one for each integer d with 0 ≤ 2d ≤ ν. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit Glue SingularFlags QuarticGap
open Polynomial hiding eval

variable {p : ℕ} [Fact p.Prime]

theorem two_unit {B : Mat ℤ_[p]} (h : singles B = 0)
    (ht : IsUnit ((delta (axis B)).derivative.eval 0)) : ‖(2 : ℚ_[p])‖ = 1 := by
  obtain ⟨ha,hb⟩ := axis_ab h 0
  rw [← disc_eq (axis B) 0, disc_derivative ha hb, IsUnit.mul_iff, IsUnit.mul_iff,
    IsUnit.mul_iff] at ht
  have h4 : IsUnit (-4 : ℤ_[p]) := ht.1.1.1
  rw [show (-4 : ℤ_[p]) = -1 * 2^2 by ring, IsUnit.mul_iff,
    isUnit_pow_iff (by decide : 2 ≠ 0)] at h4
  have h2 := PadicInt.isUnit_iff.mp h4.2
  rw [PadicInt.norm_def, show ((2 : ℤ_[p]) : ℚ_[p]) = 2 from
    map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 2] at h2
  exact h2

theorem pair_units {B : Mat ℤ_[p]} (h : Pairs (PadicInt.toZMod.mapMatrix B)) :
    PairUnits (asPadic B) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨(red_norm _).mp f, (red_norm _).mp e, (red_norm _).mp d, (red_norm _).mp c,
    (red_norm _).mp b, (red_norm _).mp a⟩

theorem singles_asPadic {B : Mat ℤ_[p]} (h : singles B = 0) :
    singles (asPadic B) = 0 := by
  funext i
  rw [asPadic, ← map_singles, h, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- A change of basis over the integers with all the desired local conclusions. -/
theorem normal_form (B : Mat ℤ_[p]) (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1)
    (hc : SingularFlags.Centered (transform g (PadicInt.toZMod.mapMatrix B)))
    (hp : Pairs (transform g (PadicInt.toZMod.mapMatrix B)))
    (hh : (hessian (transform g (PadicInt.toZMod.mapMatrix B))).det ≠ 0)
    (ht : tangent (transform g (PadicInt.toZMod.mapMatrix B)) (Matrix.single 0 0 1) ≠ 0) :
    ∃ u : G' ℤ_[p], let D := asPadic (u • B)
    ‖(2 : ℚ_[p])‖ = 1 ∧ singles D = 0 ∧ PairUnits D ∧
      (∀ i, QuarticGap.Centered (quarticOf D i)) ∧
      ‖D 0 0‖ = ‖disc (quarticOf D 0)‖ := by
  obtain ⟨u, hs, he⟩ := align B g hg hc hh
  rw [← he] at hc hp ht
  have hz : PadicInt.toZMod ((u • B) 0 0) = 0 := hc.1
  have hu : IsUnit ((delta (axis (u • B))).derivative.eval 0) := by
    rw [← red_unit, axis_tangent _ hz]
    exact ht
  exact ⟨u, two_unit hs hu, singles_asPadic hs, pair_units hp, quartic_centered hs hz hu,
    (const_norm hs hz hu 0).symm⟩

/-- Right multiplication by the initial change of basis identifies the
integralizing cosets on the two equations. -/
theorem choices_shift (B : Mat ℚ_[p]) (g : G ℚ_[p]) :
    choices B = localMul g '' choices (g • B) := by
  ext q
  constructor
  · rintro ⟨h,rfl,hh⟩
    refine ⟨localClass (h*g⁻¹), ?_, by rw [localMul_mk, inv_mul_cancel_right]⟩
    rwa [mem_choices, mul_smul, inv_smul_smul]
  · rintro ⟨_,⟨h,rfl,hh⟩,rfl⟩
    rwa [localMul_mk, mem_choices, mul_smul]

theorem disc_invariant (u : G' ℤ_[p]) (B : Mat ℤ_[p]) :
    disc (quarticOf (asPadic (u • B)) 0) = disc (quarticOf (asPadic B) 0) := by
  unfold asPadic
  rw [G'.map_smul, ← disc_transform]


/-- The whole set of integralizing cosets on the original tensor. -/
theorem nodal_choices (B : Mat ℤ_[p]) (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1)
    (hc : SingularFlags.Centered (transform g (PadicInt.toZMod.mapMatrix B)))
    (hp : Pairs (transform g (PadicInt.toZMod.mapMatrix B)))
    (hh : (hessian (transform g (PadicInt.toZMod.mapMatrix B))).det ≠ 0)
    (ht : tangent (transform g (PadicInt.toZMod.mapMatrix B)) (Matrix.single 0 0 1) ≠ 0)
    (hn : disc (quarticOf (asPadic B) 0) ≠ 0) :
    ∃ u : G' ℤ_[p], choices (asPadic B) =
      localMul (project (G'.map (algebraMap ℤ_[p] ℚ_[p]) u)) ''
        (stepClass p '' Set.Iic ((disc (quarticOf (asPadic B) 0)).valuation.toNat / 2)) := by
  obtain ⟨u,h₂,hs,hpu,hq,hd⟩ := normal_form B g hg hc hp hh ht
  have hi := asPadic_integral (u • B)
  have hu := centered_choices h₂ hi ((singles_eq_zero_iff _).mp hs) hpu hq hd
    (by rw [disc_invariant]; exact hn)
  rw [disc_invariant, asPadic, G'.map_smul] at hu
  refine ⟨u, ?_⟩
  rw [choices_shift _ (project (G'.map (algebraMap ℤ_[p] ℚ_[p]) u)), project_smul]
  exact congrArg (Set.image _) hu

/-- The nodal count in arbitrary input bases, with the identity included. -/
theorem nodal_ncard (B : Mat ℤ_[p]) (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1)
    (hc : SingularFlags.Centered (transform g (PadicInt.toZMod.mapMatrix B)))
    (hp : Pairs (transform g (PadicInt.toZMod.mapMatrix B)))
    (hh : (hessian (transform g (PadicInt.toZMod.mapMatrix B))).det ≠ 0)
    (ht : tangent (transform g (PadicInt.toZMod.mapMatrix B)) (Matrix.single 0 0 1) ≠ 0)
    (hn : disc (quarticOf (asPadic B) 0) ≠ 0) :
    (choices (asPadic B)).ncard = (disc (quarticOf (asPadic B) 0)).valuation.toNat / 2 + 1 := by
  obtain ⟨u,hu⟩ := nodal_choices B g hg hc hp hh ht hn
  have hi (v : G ℚ_[p]) : Function.Injective (localMul v) := (coset_translate v).symm.injective
  rw [hu, Set.ncard_image_of_injective _ (hi _),
    Set.ncard_image_of_injective _ (step_injective p), Set.ncard_Iic_nat]

end TwoMarked.NodalLift
