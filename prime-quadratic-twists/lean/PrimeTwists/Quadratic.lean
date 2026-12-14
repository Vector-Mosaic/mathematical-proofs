module

public import PrimeTwists.Frobenius
public import TauCeti.NumberTheory.NumberField.Frobenius
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Instances.Int

@[expose] public section

/-!
# Quadratic characters of the absolute Galois group

Compute the action on a chosen square root using the finite Galois field it generates.
This finite level gives both continuity and the arithmetic Frobenius formula.
At an infinite place the squared norm of the embedded root determines the sign.
-/

namespace PrimeTwists

open scoped NumberField
open NumberField.ComplexEmbedding

/-- The character associated to a nonzero integer, with its witnessing root. -/
structure QuadraticAction (d : ℤ) where
  nonzero : d ≠ 0
  root : AlgebraicClosure ℚ
  square : root ^ 2 = (d : AlgebraicClosure ℚ)
  χ : GQ →* ℤˣ
  continuous : Continuous χ
  law : ∀ g : GQ, g root = ((χ g : ℤ) : AlgebraicClosure ℚ) * root

/-- Complex conjugation lifts to the algebraic closure under every embedding. -/
theorem exists_conjugation (ι : AlgebraicClosure ℚ →+* ℂ) :
    ∃ c : GQ, IsConj ι c := by
  obtain ⟨σ, hσ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) ι (conjugate ι)
    (Subsingleton.elim _ _)
  exact ⟨σ.symm, hσ.symm⟩

namespace QuadraticAction

variable {d : ℤ}

private theorem ne_zero_of_square (hd : d ≠ 0) {x : AlgebraicClosure ℚ}
    (hx : x ^ 2 = (d : AlgebraicClosure ℚ)) : x ≠ 0 := by
  intro h
  exact hd (by simpa [h] using hx.symm)

theorem root_ne_zero (E : QuadraticAction d) : E.root ≠ 0 :=
  ne_zero_of_square E.nonzero E.square

/-- A square root can be chosen in advance, including when the character is trivial. -/
theorem exists_of_root (hd : d ≠ 0) (x : AlgebraicClosure ℚ)
    (hx : x ^ 2 = (d : AlgebraicClosure ℚ)) :
    ∃ E : QuadraticAction d, E.root = x := by
  classical
  let F := FiniteGaloisIntermediateField.adjoin ℚ {x}
  let y : F := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
  let f : Gal(F/ℚ) → ℤˣ := fun σ => if σ y = y then 1 else -1
  let s : GQ → ℤˣ := fun g => f (g.restrictNormal F)
  have hs (g : GQ) : g x = ((s g : ℤ) : AlgebraicClosure ℚ) * x := by
    have hfix : g.restrictNormal F y = y ↔ g x = x := by
      rw [← (algebraMap F (AlgebraicClosure ℚ)).injective.eq_iff,
        AlgEquiv.restrictNormal_commutes]
      rfl
    have hsq : (g x) ^ 2 = x ^ 2 := by rw [← map_pow, hx, map_intCast]
    by_cases h : g x = x
    · simp [s, f, hfix, h]
    · simpa [s, f, hfix, h] using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left h
  have cancel (u v : ℤˣ)
      (h : ((u : ℤ) : AlgebraicClosure ℚ) * x = ((v : ℤ) : AlgebraicClosure ℚ) * x) :
      u = v :=
    Units.ext (Int.cast_injective (mul_right_cancel₀ (ne_zero_of_square hd hx) h))
  let χ : GQ →* ℤˣ :=
    { toFun := s
      map_one' := cancel _ _ (by rw [← hs]; simp)
      map_mul' := fun g h => cancel _ _ (by
        rw [← hs, AlgEquiv.mul_apply, hs h, map_mul, map_intCast, hs g,
          Units.val_mul, Int.cast_mul, ← mul_assoc, mul_comm _ ((s g : ℤ) : AlgebraicClosure ℚ)]) }
  have hc : Continuous χ :=
    (continuous_of_discreteTopology (f := f)).comp
      (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)
  exact ⟨⟨hd, x, hx, χ, hc, hs⟩, rfl⟩

theorem «exists» (hd : d ≠ 0) : Nonempty (QuadraticAction d) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d : AlgebraicClosure ℚ) (n := 2) zero_lt_two
  obtain ⟨E, _⟩ := exists_of_root hd x hx
  exact ⟨E⟩

/-- A single action formula determines the character value. -/
theorem χ_eq_of_action (E : QuadraticAction d) (g : GQ) {a : ℤ}
    (ha : g E.root = (a : AlgebraicClosure ℚ) * E.root) : (E.χ g : ℤ) = a :=
  Int.cast_injective (mul_right_cancel₀ E.root_ne_zero ((E.law g).symm.trans ha))

/-- The other choice of square root gives the same action formula. -/
theorem law_of_square (E : QuadraticAction d) (g : GQ) {x : AlgebraicClosure ℚ}
    (hx : x ^ 2 = (d : AlgebraicClosure ℚ)) :
    g x = ((E.χ g : ℤ) : AlgebraicClosure ℚ) * x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans E.square.symm) with rfl | rfl
  · exact E.law g
  · rw [map_neg, E.law, mul_neg]

theorem χ_unique (E F : QuadraticAction d) : E.χ = F.χ := by
  ext g
  exact E.χ_eq_of_action g (F.law_of_square g E.square)

theorem fix_iff (E : QuadraticAction d) (g : GQ) :
    g E.root = E.root ↔ E.χ g = 1 := by
  constructor
  · intro h
    apply Units.ext
    exact E.χ_eq_of_action g (by simp [h])
  · intro h
    simp [E.law, h]

theorem neg_iff (E : QuadraticAction d) (g : GQ) :
    g E.root = -E.root ↔ E.χ g = -1 := by
  constructor
  · intro h
    apply Units.ext
    exact E.χ_eq_of_action g (by simp [h])
  · intro h
    simp [E.law, h]

/-- The finite-level Frobenius formula applies to the simultaneous absolute lift. -/
theorem at_frob (E : QuadraticAction d) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : ¬ (p : ℤ) ∣ d) : (E.χ (frob p) : ℤ) = @legendreSym p ⟨hp⟩ d := by
  have : Fact p.Prime := ⟨hp⟩
  let F := FiniteGaloisIntermediateField.adjoin ℚ {E.root}
  let y : F := ⟨E.root, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
  have hy : y ^ 2 = algebraMap ℤ F d := by
    change y ^ 2 = (d : F)
    apply (algebraMap F (AlgebraicClosure ℚ)).injective
    rw [map_pow, map_intCast]
    exact E.square
  obtain ⟨Q, _, hQ, hσ⟩ := frob_spec p hp F
  have h := NumberField.isArithFrobAt_apply_sqrt ho hd hy Q hσ
  apply E.χ_eq_of_action
  have h' := congrArg (algebraMap F (AlgebraicClosure ℚ)) h
  rw [AlgEquiv.restrictNormal_commutes, map_zsmul, zsmul_eq_mul] at h'
  exact h'

theorem at_frob_of_coprime (E : QuadraticAction d) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : Nat.Coprime p d.natAbs) : (E.χ (frob p) : ℤ) = @legendreSym p ⟨hp⟩ d :=
  E.at_frob hp ho (mt Int.natCast_dvd.mp (hp.coprime_iff_not_dvd.mp hd))

/-- Under any complex embedding the character takes the sign of the radicand. -/
theorem at_conj_of_apply (E : QuadraticAction d) {ι : AlgebraicClosure ℚ →+* ℂ} {c : GQ}
    (hc : ∀ x, ι (c x) = star (ι x)) : (E.χ c : ℤ) = d.sign := by
  have he : ((E.χ c : ℤ) : ℂ) * ι E.root = star (ι E.root) := by
    rw [← hc, E.law, map_mul, map_intCast]
  have he' : (((E.χ c : ℤ) * d : ℤ) : ℂ) = Complex.normSq (ι E.root) := by
    rw [Int.cast_mul, ← map_intCast ι d, ← E.square, map_pow, sq, ← mul_assoc, he, mul_comm]
    exact Complex.mul_conj _
  have hpos : 0 < (E.χ c : ℤ) * d := by
    have h := congrArg Complex.re he'
    rw [Complex.intCast_re, Complex.ofReal_re] at h
    have h' : 0 < (((E.χ c : ℤ) * d : ℤ) : ℝ) :=
      h.symm ▸ Complex.normSq_pos.mpr ((map_ne_zero_iff ι ι.injective).mpr E.root_ne_zero)
    exact_mod_cast h'
  rcases Int.units_eq_one_or (E.χ c) with h | h
  · rw [h] at hpos ⊢
    exact (Int.sign_eq_one_of_pos (by simpa using hpos)).symm
  · rw [h] at hpos ⊢
    exact (Int.sign_eq_neg_one_of_neg (by simpa using hpos)).symm

theorem at_conj (E : QuadraticAction d) {ι : AlgebraicClosure ℚ →+* ℂ} {c : GQ}
    (hc : IsConj ι c) : (E.χ c : ℤ) = d.sign :=
  E.at_conj_of_apply hc.eq

theorem at_conj_neg (E : QuadraticAction d) {ι : AlgebraicClosure ℚ →+* ℂ} {c : GQ}
    (hc : IsConj ι c) (hd : d < 0) : E.χ c = -1 :=
  Units.ext ((E.at_conj hc).trans (Int.sign_eq_neg_one_of_neg hd))

theorem conjugates_root (E : QuadraticAction d) {ι : AlgebraicClosure ℚ →+* ℂ} {c : GQ}
    (hc : IsConj ι c) (hd : d < 0) : c E.root = -E.root :=
  (E.neg_iff c).mpr (E.at_conj_neg hc hd)

variable {e : ℤ}

/-- The character of the product acts on the product of the chosen roots.
In particular this gives the imaginary quadratic character used in inert-prime detection. -/
noncomputable def mul (E : QuadraticAction d) (F : QuadraticAction e) :
    QuadraticAction (d * e) where
  nonzero := mul_ne_zero E.nonzero F.nonzero
  root := E.root * F.root
  square := by rw [mul_pow, E.square, F.square, Int.cast_mul]
  χ := E.χ * F.χ
  continuous := E.continuous.mul F.continuous
  law g := by
    rw [map_mul, E.law, F.law, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul, mul_mul_mul_comm]

theorem mul_χ (E : QuadraticAction d) (F : QuadraticAction e) :
    (E.mul F).χ = E.χ * F.χ := rfl

theorem mul_at_conj_neg (E : QuadraticAction d) (F : QuadraticAction e)
    {ι : AlgebraicClosure ℚ →+* ℂ} {c : GQ} (hc : ∀ x, ι (c x) = star (ι x))
    (hd : d * e < 0) : (E.χ * F.χ) c = -1 :=
  Units.ext (((E.mul F).at_conj_of_apply hc).trans (Int.sign_eq_neg_one_of_neg hd))

theorem mul_at_frob (E : QuadraticAction d) (F : QuadraticAction e)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hd : ¬ (p : ℤ) ∣ d * e) :
    ((E.χ * F.χ) (frob p) : ℤ) = @legendreSym p ⟨hp⟩ (d * e) :=
  (E.mul F).at_frob hp ho hd

#print axioms exists_conjugation
#print axioms QuadraticAction.exists_of_root
#print axioms QuadraticAction.exists
#print axioms QuadraticAction.root_ne_zero
#print axioms QuadraticAction.χ_eq_of_action
#print axioms QuadraticAction.law_of_square
#print axioms QuadraticAction.χ_unique
#print axioms QuadraticAction.fix_iff
#print axioms QuadraticAction.neg_iff
#print axioms QuadraticAction.at_frob
#print axioms QuadraticAction.at_frob_of_coprime
#print axioms QuadraticAction.at_conj_of_apply
#print axioms QuadraticAction.at_conj
#print axioms QuadraticAction.at_conj_neg
#print axioms QuadraticAction.conjugates_root
#print axioms QuadraticAction.mul
#print axioms QuadraticAction.mul_χ
#print axioms QuadraticAction.mul_at_conj_neg
#print axioms QuadraticAction.mul_at_frob

end QuadraticAction

end PrimeTwists
