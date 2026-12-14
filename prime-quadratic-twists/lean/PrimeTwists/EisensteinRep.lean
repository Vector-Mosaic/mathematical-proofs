module

public import PrimeTwists.Attached
public import PrimeTwists.ComplexAdic
public import PrimeTwists.Cyclotomic

@[expose] public section

/-!
# The integral representation of a weight-two Eisenstein trace

Use the two finite characters evaluated on the cyclotomic exponent at the
level. Twist the second by the continuous 2-adic cyclotomic character. The
embedding of complex coefficients need not be continuous, since its input
on either finite character ranges over a finite set of roots of unity.
-/

noncomputable section

namespace PrimeTwists

open ComplexAdic

variable {N : ℕ} [NeZero N]

/-- Only finite-order values of the character are sent through the
coefficient embedding. Thus these values land in the valuation ring. -/
private def integralChar (ι : ℂ →+* B) (α : (ZMod N)ˣ →* ℂˣ) : (ZMod N)ˣ →* R :=
  (ι.toMonoidHom.comp ((Units.coeHom ℂ).comp α)).codRestrict R fun x => by
    apply integral_of_pow_eq_one ι (orderOf_pos x).ne'
    change (α x : ℂ) ^ orderOf x = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]

private def pair (x y : GQ →* R) : GQ →* Matrix (Fin 2) (Fin 2) R :=
  (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom.comp
    (MonoidHom.pi (fun i : Fin 2 => if i = 0 then x else y))

private theorem pair_entries (x y : GQ →* R) (g : GQ) (i j : Fin 2) :
    pair x y g i j = if i = j then (if i = 0 then x g else y g) else 0 := by
  by_cases hi : i = 0 <;> simp [pair, Matrix.diagonal_apply, hi]

private theorem pair_continuous {x y : GQ →* R} (hx : Continuous x) (hy : Continuous y)
    (i j : Fin 2) : Continuous (fun g => pair x y g i j) := by
  simp_rw [pair_entries]
  by_cases hij : i = j
  · by_cases hi : i = 0
    · simpa only [ite_eq_left hij, ite_eq_left hi] using hx
    · simpa only [ite_eq_left hij, ite_eq_right hi] using hy
  · simp only [ite_eq_right hij]
    exact continuous_const

private theorem pair_trace (x y : GQ →* R) (g : GQ) :
    (pair x y g).trace = x g + y g := by
  simp [Matrix.trace_fin_two, pair_entries]

private theorem pair_det (x y : GQ →* R) (g : GQ) :
    (pair x y g).det = x g * y g := by
  simp [Matrix.det_fin_two, pair_entries]

/-- The two diagonal characters are α and the cyclotomic twist of β.
The level is even so every prime under consideration is odd. -/
theorem IsEisensteinTrace.attached {χ : (ZMod N)ˣ →* ℂˣ} {t : ℕ → ℂ}
    (ht : IsEisensteinTrace χ t) (ι : ℂ →+* B) (h2 : 2 ∣ N) : Attached ι χ t := by
  obtain ⟨α, β, hχ, ht'⟩ := ht
  obtain ⟨u, hu, huf⟩ := cyclotomic_units_of_frobenius N (NeZero.pos N) frob frob_spec
  let f (a : (ZMod N)ˣ →* ℂˣ) := (integralChar ι a).comp u
  have hf (a : (ZMod N)ˣ →* ℂˣ) : Continuous (f a) :=
    continuous_def.mpr fun S _ => hu ((integralChar ι a) ⁻¹' S)
  have hval (a : (ZMod N)ˣ →* ℂˣ) (g : GQ) : (f a g : B) = ι (a (u g) : ℂ) := rfl
  let c := (PadicComplex.integralCoefficientMap 2).toMonoidHom.comp cyclotomicTwo
  have hc : Continuous c :=
    (PadicComplex.continuous_integralCoefficientMap 2).comp continuous_cyclotomicTwo
  refine ⟨pair (f α) (c * f β), pair_continuous (hf α) (hc.mul (hf β)), ?_⟩
  intro p hp h
  have hcval : (c (frob p) : B) = p := by
    change (PadicComplex.integralCoefficientMap 2 (cyclotomicTwo (frob p)) : B) = p
    rw [cyclotomicTwo_frob p hp (h.of_dvd_right h2), map_natCast]
    rfl
  rw [pair_trace, pair_det, MonoidHom.mul_apply, ht' p hp h, ← hχ, MonoidHom.mul_apply]
  change (f α (frob p) : B) + (c (frob p) : B) * (f β (frob p) : B) = _ ∧
    (f α (frob p) : B) * ((c (frob p) : B) * (f β (frob p) : B)) = _
  rw [hval, hval, huf p hp h, hcval, Units.val_mul, map_add, map_mul, map_mul, map_mul,
    map_natCast]
  exact ⟨rfl, mul_left_comm _ _ _⟩

#print axioms IsEisensteinTrace.attached

end PrimeTwists
