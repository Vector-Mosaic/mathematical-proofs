module

public import PrimeTwists.FrickeTwistMatrix

@[expose] public section

/-!
# Fricke eigenvalue of a primitive quadratic twist

The finite Fourier transform of a primitive character is supported on
units. The permutation a ↦ −(N a)⁻¹ of those units pairs the translates
interchanged by the Fricke matrix at level N m². For a quadratic character
the two Fourier weights differ by the factor χ(−N).
-/

namespace PrimeTwists

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti ZMod
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm

variable {N m : ℕ}

/-- Pair the units without using representatives or a primality hypothesis
on the conductor. -/
private theorem exists_translate_pairing (hcop : N.Coprime m) :
    ∃ e : Equiv.Perm (ZMod m)ˣ, ∀ a : (ZMod m)ˣ,
      (N : ZMod m) * a * (e a : ZMod m) = -1 := by
  let u := ZMod.unitOfCoprime N hcop
  refine ⟨((Equiv.mulLeft u).trans (Equiv.inv _)).trans (Equiv.mulLeft (-1)), ?_⟩
  intro a
  change (u : ZMod m) * a * ↑((-1 : (ZMod m)ˣ) * (u * a)⁻¹) = -1
  rw [← Units.val_mul, ← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
  simp

variable [NeZero m]

/-- The same Gauss sum occurs on both sides. No choice of its square root
or division by a Gauss sum enters the calculation. -/
private theorem fourier_weight_of_pair (χ : DirichletCharacter ℂ m)
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    {a b : ZMod m} (hab : (N : ZMod m) * a * b = -1) :
    𝓕 χ a = χ (-(N : ZMod m)) * 𝓕 χ b := by
  have hc : χ (-a) * χ ((N : ZMod m) * b) = 1 := by
    rw [← map_mul, neg_mul, mul_left_comm, ← mul_assoc, hab, neg_neg, map_one]
  have ha : χ (-a) = χ ((N : ZMod m) * b) := by
    calc
      _ = (χ (-a))⁻¹ := by rw [← MulChar.inv_apply_eq_inv', hquad.inv]
      _ = _ := inv_eq_of_mul_eq_one_right hc
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum,
    hprim.fourierTransform_eq_inv_mul_gaussSum, hquad.inv, ha, ← mul_assoc, ← map_mul,
    neg_mul_neg]

/-- Only unit translates contribute to a primitive twist. -/
private theorem twist_as_sum (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive)
    (hN : N * m ∣ N * m ^ 2) (hm : m * m ∣ N * m ^ 2) :
    ⇑(CuspForm.twist χ hN hm f) = (m : ℂ)⁻¹ • ∑ a : (ZMod m)ˣ,
      𝓕 χ a • (⇑f ∣[(2 : ℤ)] upperRightHom (((a : ZMod m).val : ℝ) / m)) := by
  let v (a : ZMod m) := 𝓕 χ a • (⇑f ∣[(2 : ℤ)] upperRightHom ((a.val : ℝ) / m))
  have hsum : ∑ a : (ZMod m)ˣ, v a = ∑ a : ZMod m, v a := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
    intro a ha
    have hna : ¬ IsUnit (-a) := by
      intro h
      have hunit : IsUnit a := by simpa only [neg_neg] using h.neg
      exact ha hunit
    dsimp only [v]
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum, MulChar.map_nonunit _ hna,
      zero_mul, zero_smul]
  change _ = (m : ℂ)⁻¹ • ∑ a : (ZMod m)ˣ, v a
  rw [hsum]
  ext z
  simp only [CuspForm.twist_apply, v, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ModularForm.slash_upperRightHom_apply]

variable [NeZero N]

/-- The normalized Fricke eigenvalue of the actual translated cusp form. -/
theorem normalizedFricke_twist (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hne : f ∈ cuspFormCharSpace 2 1) {c : ℂ}
    (hw : normalizedFrickeOperatorCusp 2 f = c • f)
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hcop : N.Coprime m) (hN : N * m ∣ N * m ^ 2) (hm : m * m ∣ N * m ^ 2) :
    normalizedFrickeOperatorCusp 2 (CuspForm.twist χ hN hm f) =
      (c * χ (-(N : ZMod m))) • CuspForm.twist χ hN hm f := by
  obtain ⟨e, he⟩ := exists_translate_pairing hcop
  apply DFunLike.coe_injective
  rw [coe_fricke_weight_two, FunLike.coe_smul, twist_as_sum f χ hprim,
    ModularForm.smul_slash_of_det_pos 2 val_det_frickeGL_pos, SlashAction.sum_slash,
    smul_comm (c * χ (-(N : ZMod m))) ((m : ℂ)⁻¹)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  rw [ModularForm.smul_slash_of_det_pos 2 val_det_frickeGL_pos,
    fricke_translate_slash f hne hw (he a), fourier_weight_of_pair χ hprim hquad (he a),
    smul_smul, smul_smul]
  congr 1
  ring

/-- For every primitive quadratic character of conductor prime to N there
is a cusp form at level N m² with the twisted coefficients and Fricke
eigenvalue −w χ(−N). This statement includes every coefficient at bad primes. -/
theorem exists_fricke_twist (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hne : f ∈ cuspFormCharSpace 2 1) {w : ℤ}
    (hw : normalizedFrickeOperatorCusp 2 f = (-(w : ℂ)) • f)
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hcop : N.Coprime m) :
    ∃ g : CuspForm ((Gamma1 (N * m ^ 2)).map (mapGL ℝ)) 2,
      (∀ n : ℕ, (qExpansion 1 g).coeff n = χ n * (qExpansion 1 f).coeff n) ∧
      normalizedFrickeOperatorCusp 2 g = (-(w : ℂ) * χ (-(N : ZMod m))) • g := by
  have hN : N * m ∣ N * m ^ 2 := by
    rw [sq, ← mul_assoc]
    exact dvd_mul_right _ _
  have hm : m * m ∣ N * m ^ 2 := by
    rw [sq]
    exact dvd_mul_left _ _
  exact ⟨CuspForm.twist χ hN hm f, CuspForm.qExpansion_twist_coeff χ hN hm f,
    normalizedFricke_twist f hne hw χ hprim hquad hcop hN hm⟩

#print axioms normalizedFricke_twist
#print axioms exists_fricke_twist

end PrimeTwists
