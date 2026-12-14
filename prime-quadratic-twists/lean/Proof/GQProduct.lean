import GQ

/-!
# Root numbers after multiplication by an odd squarefree Jacobi character

For coprime m and n, use the representatives n x + m y with x modulo m
and y modulo n. The additive character then factors with no inverses.
The two multiplicative factors at n and m account for the finite places.
If both characters are odd the quotient of the archimedean phases is −1.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex
open scoped Classical Real

variable {m n : ℕ} [NeZero m] [NeZero n]

private def scaledCRT (hc : m.Coprime n) :
    ZMod m × ZMod n ≃ ZMod (m*n) :=
  (Equiv.prodCongr (ZMod.unitOfCoprime n hc.symm).mulLeft
    (ZMod.unitOfCoprime m hc).mulLeft).trans (ZMod.chineseRemainder hc).symm.toEquiv

omit [NeZero m] [NeZero n] in
private theorem scaledCRT_components (hc : m.Coprime n) (x : ZMod m) (y : ZMod n) :
    ZMod.chineseRemainder hc (scaledCRT hc (x,y)) = (n * x, m * y) := by
  simp only [scaledCRT, Equiv.trans_apply, Equiv.prodCongr_apply,
    Units.mulLeft_apply, ZMod.coe_unitOfCoprime]
  exact (ZMod.chineseRemainder hc).apply_symm_apply (n * x, m * y)

private theorem scaledCRT_eq (hc : m.Coprime n) (x : ZMod m) (y : ZMod n) :
    scaledCRT hc (x,y) = ((n*x.val + m*y.val : ℕ) : ZMod (m*n)) := by
  apply (ZMod.chineseRemainder hc).injective
  rw [scaledCRT_components, map_natCast]
  apply Prod.ext <;> simp

private theorem std_scaledCRT (hc : m.Coprime n) (x : ZMod m) (y : ZMod n) :
    ZMod.stdAddChar (scaledCRT hc (x,y)) = ZMod.stdAddChar x * ZMod.stdAddChar y := by
  rw [scaledCRT_eq, e_natCast]
  conv_rhs => rw [← x.natCast_zmod_val, ← y.natCast_zmod_val, e_natCast, e_natCast, ← exp_add]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

variable (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ (m*n))
    (hξ : ∀ k : ℕ, ξ k = ψ k * (jacobiSym (k : ℤ) n : ℂ)) (hc : m.Coprime n)

include hξ in
private theorem product_crt (z : ZMod (m*n)) :
    ξ z = ψ ((ZMod.chineseRemainder hc) z).1 *
      jacobiValue n ((ZMod.chineseRemainder hc) z).2 := by
  rw [← z.natCast_zmod_val, hξ, map_natCast (ZMod.chineseRemainder hc),
    Prod.fst_natCast, Prod.snd_natCast, jacobiValue_natCast]

include hξ hc

theorem jacobi_product_gaussSum :
    gaussSum ξ ZMod.stdAddChar =
      (ψ n * gaussSum ψ ZMod.stdAddChar) *
      (jacobiValue n m * ∑ y : ZMod n, jacobiValue n y * ZMod.stdAddChar y) := by
  unfold gaussSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_product_equiv (scaledCRT hc) _ _ _ ?_
  intro x y
  rw [product_crt ψ ξ hξ hc, scaledCRT_components, std_scaledCRT]
  simp only [map_mul, jacobiValue_mul]
  ring

private theorem product_phase (ho : Odd n) :
    I ^ (if ψ.Even then 0 else 1 : ℕ) * (if n % 4 = 1 then 1 else I) =
    I ^ (if ξ.Even then 0 else 1 : ℕ) * (if n % 4 = 1 then 1 else ψ (-1)) := by
  have hz := product_crt ψ ξ hξ hc (-1)
  simp only [map_neg, map_one, Prod.fst_neg, Prod.fst_one, Prod.snd_neg,
    Prod.snd_one, jacobiValue_neg_one ho] at hz
  rcases ψ.even_or_odd with he | he
  · change ψ (-1) = 1 at he
    by_cases h : n % 4 = 1 <;> norm_num [DirichletCharacter.Even, hz, he, h]
  · change ψ (-1) = -1 at he
    by_cases h : n % 4 = 1 <;> norm_num [DirichletCharacter.Even, hz, he, h]

omit hξ hc in
private theorem recover_sum {a : ℕ} [NeZero a] (φ : DirichletCharacter ℂ a) :
    gaussSum φ ZMod.stdAddChar =
      φ.rootNumber * (√a : ℝ) * I ^ (if φ.Even then 0 else 1 : ℕ) := by
  have ha : (↑(√a : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos a))).ne'
  rw [DirichletCharacter.rootNumber, nat_cpow_half, div_mul_cancel₀ _ ha,
    div_mul_cancel₀ _ (pow_ne_zero _ I_ne_zero)]

/-- The product formula applies to arbitrary fixed characters, with no
primitivity assumption needed for the equality of the defining expressions. -/
theorem jacobi_product_rootNumber (ho : Odd n) (hs : Squarefree n) :
    ξ.rootNumber = ψ.rootNumber * ψ n * (jacobiSym (m : ℤ) n : ℂ) *
      (if n % 4 = 1 then 1 else ψ (-1)) := by
  have hmn : (↑(√(m*n : ℕ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (m*n)))).ne'
  apply mul_right_cancel₀ hmn
  apply mul_right_cancel₀ (pow_ne_zero (if ξ.Even then 0 else 1 : ℕ) I_ne_zero)
  rw [← recover_sum ξ, jacobi_product_gaussSum ψ ξ hξ hc, jacobi_gauss_sum ho hs,
    jacobiValue_natCast, recover_sum ψ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m),
    ofReal_mul]
  linear_combination ψ.rootNumber * ψ n * (jacobiSym (m : ℤ) n : ℂ) *
    (↑(√m : ℝ) : ℂ) * (↑(√n : ℝ) : ℂ) * product_phase ψ ξ hξ hc ho

/-- A single value for the entire residue class of n modulo 4m. -/
theorem jacobi_product_rootNumber_residue (ho : Odd n) (hs : Squarefree n)
    {t : ℕ} (ht : n ≡ t [MOD 4*m]) :
    ξ.rootNumber = ψ.rootNumber * ψ t * (jacobiSym (m : ℤ) t : ℂ) *
      (if t % 4 = 1 then 1 else ψ (-1)) := by
  have h4 : n % 4 = t % 4 := ht.of_dvd (dvd_mul_right 4 m)
  have hm : (n : ZMod m) = (t : ZMod m) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht.of_dvd (dvd_mul_left m 4))
  have hot : Odd t := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  rw [jacobi_product_rootNumber ψ ξ hξ hc ho hs, hm, h4,
    jacobiSym.mod_right' m ho, jacobiSym.mod_right' m hot, show n % (4*m) = t % (4*m) from ht]

#print axioms jacobi_product_rootNumber
#print axioms jacobi_product_rootNumber_residue

end PrimeTwists.Moment
