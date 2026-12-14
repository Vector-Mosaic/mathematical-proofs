module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

@[expose] public section

/-!
# Point counts for an integral quadratic twist

At an odd prime, completing the square counts each fibre by its discriminant.
In characteristic two the fibre is an equation over the two-element field.
The count includes every affine solution, so the trace comparison also applies
to the reduction of a minimal model with a node or a cusp.
-/

noncomputable section

namespace PrimeTwists.TwistCoefficients

open WeierstrassCurve TauCeti

section Count

variable {F : Type*} [Field F]

private def fibre (a b : F) : ℤ := Nat.card {y : F // y ^ 2 + a * y = b}

private def linear (W : WeierstrassCurve F) (x : F) := W.a₁ * x + W.a₃

private def cubic (W : WeierstrassCurve F) (x : F) :=
  x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆

private theorem trace_sum [Fintype F] (W : WeierstrassCurve F) :
    W.frobeniusTrace = ∑ x : F, (1 - fibre (linear W x) (cubic W x)) := by
  have he (x y : F) : W.toAffine.Equation x y ↔ y ^ 2 + linear W x * y = cubic W x := by
    rw [Affine.equation_iff, linear, cubic, add_mul, ← add_assoc]
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation), Nat.card_sigma]
  simp_rw [he]
  simp only [fibre, Nat.card_eq_fintype_card, Nat.cast_add, Nat.cast_sum, Nat.cast_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private theorem fibre_odd [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) (a b : F) :
    fibre a b = quadraticChar F (a ^ 2 + 4 * b) + 1 := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hF
    linear_combination -h
  let e := (Equiv.mulLeft₀ 2 h2).trans (Equiv.addRight a)
  have he (y : F) : y ^ 2 + a * y = b ↔ (e y) ^ 2 = a ^ 2 + 4 * b := by
    change _ ↔ (2 * y + a) ^ 2 = _
    rw [show (2 * y + a) ^ 2 = a ^ 2 + 4 * (y ^ 2 + a * y) by ring,
      add_right_inj, mul_right_inj' (show (4 : F) ≠ 0 by
        rw [show (4 : F) = 2 ^ 2 by ring]
        exact pow_ne_zero _ h2)]
  rw [fibre, Nat.card_congr (e.subtypeEquiv (q := fun z => z ^ 2 = a ^ 2 + 4 * b) he)]
  have hc := quadraticChar_card_sqrts hF (a ^ 2 + 4 * b)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hc
  exact hc

private theorem fibre_twist (W : WeierstrassCurve F) (n x : F) :
    fibre (linear (W.quadraticTwistOf 1 n) ((1 - 4 * n) * x))
      (cubic (W.quadraticTwistOf 1 n) ((1 - 4 * n) * x)) =
    fibre ((1 - 4 * n) * linear W x)
      ((1 - 4 * n) ^ 2 * ((1 - 4 * n) * cubic W x - n * (linear W x) ^ 2)) := by
  congr 1 <;> simp only [linear, cubic, a₁_quadraticTwistOf, a₂_quadraticTwistOf,
    a₃_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

private theorem trace_fibre [Fintype F] (W : WeierstrassCurve F) {n : F}
    (hd : 1 - 4 * n ≠ 0) (χ : ℤ)
    (h : ∀ a b : F, 1 - fibre ((1 - 4 * n) * a)
      ((1 - 4 * n) ^ 2 * ((1 - 4 * n) * b - n * a ^ 2)) = χ * (1 - fibre a b)) :
    (W.quadraticTwistOf 1 n).frobeniusTrace = χ * W.frobeniusTrace := by
  rw [trace_sum, trace_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ _ hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change 1 - fibre (linear _ ((1 - 4 * n) * x)) (cubic _ ((1 - 4 * n) * x)) = _
  rw [fibre_twist, h]

private theorem trace_odd [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    (hF : ringChar F ≠ 2) {n : F} (hd : 1 - 4 * n ≠ 0) :
    (W.quadraticTwistOf 1 n).frobeniusTrace = quadraticChar F (1 - 4 * n) * W.frobeniusTrace := by
  apply trace_fibre W hd
  intro a b
  have he : ((1 - 4 * n) * a) ^ 2 + 4 * ((1 - 4 * n) ^ 2 * ((1 - 4 * n) * b - n * a ^ 2)) =
      (1 - 4 * n) ^ 2 * ((1 - 4 * n) * (a ^ 2 + 4 * b)) := by ring
  rw [fibre_odd hF, fibre_odd hF, he, map_mul, quadraticChar_sq_one' hd, one_mul, map_mul]
  ring

private theorem fibre_two (a b : ZMod 2) :
    1 - fibre a (b - a ^ 2) = -(1 - fibre a b) := by
  unfold fibre
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert a b
  decide

private theorem trace_two (W : WeierstrassCurve (ZMod 2)) {n d : ℤ} (he : d = 1 - 4 * n) :
    (W.quadraticTwistOf 1 n).frobeniusTrace = kroneckerSym d 2 * W.frobeniusTrace := by
  rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hu : 1 - 4 * (n : ZMod 2) ≠ 0 := by simp [h4]
  apply trace_fibre W hu
  intro a b
  by_cases h : 2 ∣ n
  · have h0 : (n : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using h)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [h0]
  · have h1 : (n : ZMod 2) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      norm_num
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa only [h1, h4, zero_mul, sub_zero, one_mul, one_pow, neg_one_mul] using fibre_two a b

private theorem trace_map [Finite F] {L : Type*} [Field L] [Finite L]
    (W : WeierstrassCurve F) (e : F ≃+* L) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, pointCount_def, pointCount_def,
    Nat.card_congr e.toEquiv]
  congr 3
  exact Nat.card_congr ((e.symm.toEquiv.prodCongr e.symm.toEquiv).subtypeEquiv
    (q := fun p : F × F => W.toAffine.Equation p.1 p.2) fun p => by
      simpa using (Affine.map_equation W (f := e.toRingHom) e.injective (e.symm p.1) (e.symm p.2)))

private theorem trace_zmod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    {n d : ℤ} (he : d = 1 - 4 * n) :
    (W.quadraticTwistOf 1 n).frobeniusTrace = kroneckerSym d p * W.frobeniusTrace := by
  by_cases hp : p = 2
  · subst p
    simpa only [Nat.cast_ofNat] using trace_two W he
  rw [kroneckerSym_eq_legendreSym d p hp]
  have hD : (d : ZMod p) = 1 - 4 * n := by rw [he]; push_cast; rfl
  change _ = quadraticChar (ZMod p) (d : ZMod p) * _
  rw [hD]
  by_cases h : 1 - 4 * (n : ZMod p) = 0
  · rw [h, MulChar.map_zero, zero_mul]
    exact frobeniusTrace_eq_zero_of_c₄_eq_zero _
      (by rw [Δ_quadraticTwistOf, one_pow, h]; norm_num)
      (by rw [c₄_quadraticTwistOf, one_pow, h]; norm_num)
  exact trace_odd W (by rw [ZMod.ringChar_zmod_n]; exact hp) h

/-- Over any prime field the trace, including at singular reduction, transforms by
the Kronecker symbol. This also gives zero trace at a prime dividing the twist. -/
theorem trace_twist [Finite F] (W : WeierstrassCurve F) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card F = p) {n d : ℤ} (he : d = 1 - 4 * n) :
    (W.quadraticTwistOf 1 n).frobeniusTrace = kroneckerSym d p * W.frobeniusTrace := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype F := Fintype.ofFinite F
  let e := (ZMod.ringEquivOfPrime F hp (Nat.card_eq_fintype_card.symm.trans hcard)).symm
  rw [← trace_map W e, ← trace_map (W.quadraticTwistOf _ _) e, map_quadraticTwistOf,
    map_one, map_intCast]
  exact trace_zmod _ he

end Count

#print axioms trace_twist

end PrimeTwists.TwistCoefficients

end
