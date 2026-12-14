import ECNormInj
import ECChar

/-!
# Centralizer of an action by the full ring of integers

Polarizing the degree against the identity and the CM generator gives an
explicit expression in the order for the discriminant times any commuting
endomorphism. The image of the integrally closed order is saturated.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped NumberField

section
variable {K : Type} [Field K] [IsAlgClosed K] {W : WeierstrassCurve K}
  [W.IsElliptic] {F : Canonical.Domain}

/-- The dual of the CM generator is its quadratic conjugate. -/
theorem cm_dual_theta (hc : 0 < F.c) (a : 𝓞 F.K →+* Endo W) :
    (a F.theta).dual = 1 - a F.theta := by
  let z := a F.theta
  have hz : z * z = z - (F.c : Endo W) := quadratic_action (F := F) a
  have hd : (z.degree : ℤ) = F.c := by simpa using quadratic_degree hc z hz 0
  have hn : z ≠ 0 := by
    intro h
    rw [h, Hom.degree_zero, Nat.cast_zero] at hd
    exact hc.ne hd
  change z.dual = 1 - z
  apply mul_right_cancel₀ hn
  rw [Hom.mul_def z.dual z, Hom.dual_comp_self, ← Hom.one_def, ← natCast_zsmul,
    hd, zsmul_eq_mul, mul_one, sub_mul, one_mul, hz, sub_sub_cancel]

private theorem discriminant_smul_mem (hc : 0 < F.c) (a : 𝓞 F.K →+* Endo W)
    (f : Endo W) (hf : f * a F.theta = a F.theta * f) :
    (1 - 4 * F.c : ℤ) • f ∈ Set.range a := by
  let z := a F.theta
  let B := QuadraticMap.polar (fun h : Endo W => (h.degree : ℤ))
  let t := B f 1
  let b := B f z
  have hdual : f.dual = (t : Endo W) - f := by
    rw [Hom.dual_eq_polar_smul_one_sub, zsmul_eq_mul, mul_one]
  have hcross : f.dual * z + z.dual * f = (b : Endo W) := by
    have h := Hom.dual_comp_add_dual_comp f z
    rw [← Hom.mul_def, ← Hom.mul_def, ← Hom.one_def, zsmul_eq_mul, mul_one] at h
    exact h
  have hz : z.dual = 1 - z := cm_dual_theta hc a
  change f * z = z * f at hf
  rw [hdual, hz, sub_mul, sub_mul, one_mul, hf] at hcross
  have hlin : (2 * z - 1) * f = (t : Endo W) * z - b := by
    rw [sub_mul, one_mul, two_mul, add_mul, ← hcross]
    abel
  have hs : (2 * z - 1)^2 = ((1 - 4 * F.c : ℤ) : Endo W) := by
    have h := congrArg a F.theta_relation
    rw [map_pow, map_sub, map_mul, map_ofNat, map_one, map_intCast] at h
    exact h
  refine ⟨(2 * F.theta - 1) * ((t : 𝓞 F.K) * F.theta - b), ?_⟩
  rw [map_mul, map_sub, map_mul, map_ofNat, map_one, map_sub, map_mul, map_intCast, map_intCast]
  change (2 * z - 1) * ((t : Endo W) * z - b) = _
  rw [← hlin, ← mul_assoc, ← sq, hs, zsmul_eq_mul]

end

/-- The centralizer of the CM action consists of the endomorphisms in its image. -/
theorem cm_central {K : Type} [Field K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {F : Canonical.Domain}
    (hc : 0 < F.c) (a : 𝓞 F.K →+* Endo W) (f : Endo W)
    (hf : ∀ z, f * a z = a z * f) : ∃ y, a y = f := by
  exact Hom.mem_range_of_zsmul_mem_range (ι := a) (cm_injective (F := F) a)
    (N := 1 - 4 * F.c) (by omega) (discriminant_smul_mem hc a f (hf _))

#print axioms cm_central
end PrimeTwists.Elliptic
