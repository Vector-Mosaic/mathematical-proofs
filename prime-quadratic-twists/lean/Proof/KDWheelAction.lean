import KDWheelLines

/-!
# Translation, determinant parity and reflection on the projective lines

A nonzero base vector identifies the plane with the quadratic field.
Equivariance makes a commuting map multiplication by one unit. A map
twisted by field conjugation sends that unit's index to its negative.
-/
noncomputable section
namespace PrimeTwists.Descent.Wheel
open Module Submodule

variable {q : ℕ} [Fact q.Prime] {K V : Type*} [Field K] [Algebra (ZMod q) K]
  [AddCommGroup V] [Module (ZMod q) V]

theorem coordinates (ρ : K →ₐ[ZMod q] Module.End (ZMod q) V)
    (hK : finrank (ZMod q) K = 2) (hd : finrank (ZMod q) V = 2)
    (v : V) (hv : v ≠ 0) :
    ∃ e : K ≃ₗ[ZMod q] V, ∀ x : K, e x = ρ x v := by
  have : Module.Finite (ZMod q) K := finite_of_finrank_pos (by rw [hK]; decide)
  have : Module.Finite (ZMod q) V := finite_of_finrank_pos (by rw [hd]; decide)
  let f : K →ₗ[ZMod q] V := (LinearMap.applyₗ v).comp ρ.toLinearMap
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change ρ x v = 0 at hx
    by_contra hn
    have h := congrArg (ρ (x⁻¹)) hx
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel₀ hn, map_one, one_apply_eq_self,
      map_zero] at h
    exact hv h
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hK.trans hd.symm)).mp hinj
  exact ⟨LinearEquiv.ofBijective f ⟨hinj,hsurj⟩, fun _ => rfl⟩

theorem Index.det_of_even (I : Index q K) (ρ : K →ₐ[ZMod q] Module.End (ZMod q) V)
    (hd : finrank (ZMod q) V = 2) (u : Kˣ) (hu : Even (I.val u)) :
    IsSquare (LinearMap.det (ρ (u : K))) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨v,rfl⟩ := I.surj i
  obtain ⟨r,hr⟩ := (I.eq_iff (v*v) u).mp ((I.mul v v).trans hi.symm)
  refine ⟨r * LinearMap.det (ρ (v : K)), ?_⟩
  rw [← hr, map_smul, LinearMap.det_smul, hd, Units.val_mul, map_mul, map_mul]
  ring

theorem Index.val_star [StarRing K] (I : Index q K)
    (hn : ∀ x : K, ∃ r : ZMod q, algebraMap (ZMod q) K r = x * star x)
    (u : Kˣ) :
    I.val (Units.mk0 (star (u : K)) (star_ne_zero.mpr u.ne_zero)) = -I.val u := by
  let v := Units.mk0 (star (u : K)) (star_ne_zero.mpr u.ne_zero)
  obtain ⟨r,hr⟩ := hn (u : K)
  have he : I.val 1 = I.val (u * v) := by
    apply (I.eq_iff _ _).mpr
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm.trans hr⟩
  have ho : I.val 1 = 0 := by
    have h := I.mul 1 1
    simpa using h
  rw [ho, I.mul] at he
  change I.val v = _
  exact eq_neg_of_add_eq_zero_right he.symm

#print axioms coordinates
#print axioms Index.det_of_even
#print axioms Index.val_star
end PrimeTwists.Descent.Wheel
