import ECIdealData
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# CM isomorphisms preserving a cyclic subgroup

An endomorphism preserving the subgroup has dual preserving it too, since
the dual is the trace minus the endomorphism. Thus the automorphisms of
the pair are precisely the units in its level order. Intertwining the two
actions by such an automorphism is conjugacy by its inverse.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Canonical.Domain} {n : ℕ} (A : Pair K n)

theorem Pair.unit_iff_degree (f : A.R) : IsUnit f ↔ f.val.degree = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : (u : A.R).val * (↑u⁻¹ : A.R).val = (1 : Endo A.W) :=
      congrArg (fun z : A.R => z.val) u.val_inv
    have hd := congrArg Hom.degree h
    rw [Hom.mul_def, Hom.degree_comp, Hom.one_def, Hom.degree_id] at hd
    exact Nat.dvd_one.mp ⟨_, hd.symm⟩
  · intro hd
    have hm : f.val.dual ∈ level A.T := by
      rw [Hom.dual_eq_polar_smul_one_sub]
      exact (level A.T).sub_mem ((level A.T).zsmul_mem (level A.T).one_mem _) f.property
    let g : A.R := ⟨f.val.dual, hm⟩
    refine ⟨⟨f, g, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change f.val * f.val.dual = 1
      rw [Hom.mul_def, Hom.comp_dual_self, hd, one_smul, Hom.one_def]
    · change f.val.dual * f.val = 1
      rw [Hom.mul_def, Hom.dual_comp_self, hd, one_smul, Hom.one_def]

theorem conjugacy (f g : 𝓞 F.K →+* A.R) :
    (∃ e : Isogeny A.W.toAffine A.W.toAffine, e.degree = 1 ∧
      Intertwines (F := F) ((level A.T).subtype.comp f) ((level A.T).subtype.comp g) e ∧
      ∃ k : ℤ, (Hom.ofIsogeny e).pointMap A.T = k • A.T) ↔
    ∃ u : A.Rˣ, ∀ z, f z = (u : A.R) * g z * ↑u⁻¹ := by
  constructor
  · rintro ⟨e, he, h, hk⟩
    let x : A.R := ⟨Hom.ofIsogeny e, (level_mem A.T _).mpr hk⟩
    obtain ⟨u, hu⟩ := (A.unit_iff_degree x).mpr ((Hom.degree_ofIsogeny e).trans he)
    refine ⟨u⁻¹, fun z => ?_⟩
    have hz : g z * (u : A.R) = (u : A.R) * f z := by
      rw [hu]
      exact Subtype.ext (h z)
    rw [inv_inv, mul_assoc, hz, ← mul_assoc,
      show (↑u⁻¹ : A.R) * ↑u = 1 from u.inv_val, one_mul]
  · rintro ⟨u, h⟩
    let v : A.R := ↑u⁻¹
    have hd : v.val.degree = 1 := (A.unit_iff_degree v).mp (Units.isUnit u⁻¹)
    have hv : v.val ≠ 0 := (Hom.degree_eq_zero_iff _).not.mp (hd ▸ one_ne_zero)
    obtain ⟨e, he⟩ := v.val.eq_zero_or_exists_ofIsogeny.resolve_left hv
    refine ⟨e, by rw [← Hom.degree_ofIsogeny, ← he, hd], ?_, ?_⟩
    · intro z
      rw [← he]
      have hz : g z * v = v * f z := by
        rw [h, ← mul_assoc, ← mul_assoc, show v * (u : A.R) = 1 from u.inv_val, one_mul]
      exact congrArg (fun z : A.R => z.val) hz
    · rw [← he]
      exact (level_mem A.T _).mp v.property

#print axioms Pair.unit_iff_degree
#print axioms conjugacy

end PrimeTwists.Elliptic
