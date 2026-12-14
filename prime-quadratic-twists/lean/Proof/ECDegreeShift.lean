import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Interpolation of elliptic-curve degrees

The degree of f + n g is quadratic in n. Its second difference is twice
the degree of g, so for a prime-to-p bridge g one of 0, 1, 2 is a good
shift. Translating that shift by p supplies three distinct values for
integral interpolation.
-/

namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny

variable {K : Type} [Field K] {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

private theorem shift_formula (f g : Hom W.toAffine V.toAffine) (n : ℕ) :
    ((f + n • g).degree : ℤ) = f.degree + (n : ℤ) ^ 2 * g.degree +
      n * (Hom.degreeForm W.toAffine V.toAffine).polarBilin f g := by
  let Q := Hom.degreeForm W.toAffine V.toAffine
  rw [← natCast_zsmul]
  change Q (f + (n : ℤ) • g) = Q f + (n : ℤ) ^ 2 * Q g + n * Q.polarBilin f g
  rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul, sq]

/-- Three distinct shifts whose degrees are all prime to p. -/
theorem exists_coprime_shifts {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (f g : Hom W.toAffine V.toAffine) (hg : p.Coprime g.degree) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ p.Coprime (f + i • g).degree ∧
      p.Coprime (f + j • g).degree ∧ p.Coprime (f + k • g).degree := by
  let t := (Hom.degreeForm W.toAffine V.toAffine).polarBilin f g
  let q : ZMod p → ZMod p := fun x => f.degree + x ^ 2 * g.degree + x * t
  have hcast (n : ℕ) : p.Coprime n ↔ (n : ZMod p) ≠ 0 := by
    rw [(Fact.out : p.Prime).coprime_iff_not_dvd, Ne, ZMod.natCast_eq_zero_iff]
  have hgood (n : ℕ) : p.Coprime (f + n • g).degree ↔ q n ≠ 0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) (shift_formula f g n)
    simp only [map_add, map_mul, map_pow, map_natCast] at h
    rw [hcast, h]
    rfl
  have hex : ∃ n : ℕ, q n ≠ 0 := by
    by_contra! h
    have htwo : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    apply mul_ne_zero htwo ((hcast _).mp hg)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [q, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
    linear_combination h0 - 2 * h1 + h2
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, n + p, n + p + p, by omega, by omega, (hgood _).mpr hn, ?_, ?_⟩
  · rw [hgood, Nat.cast_add, ZMod.natCast_self, add_zero]
    exact hn
  · rw [hgood, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, add_zero]
    exact hn

/-- Equality of the shifted degrees at three distinct indices determines the initial degree. -/
theorem degree_eq_of_three_shifts {L : Type} [Field L]
    {W' V' : WeierstrassCurve L} [W'.IsElliptic] [V'.IsElliptic]
    (f g : Hom W.toAffine V.toAffine) (f' g' : Hom W'.toAffine V'.toAffine)
    {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : (f + i • g).degree = (f' + i • g').degree)
    (hj : (f + j • g).degree = (f' + j • g').degree)
    (hk : (f + k • g).degree = (f' + k • g').degree) : f.degree = f'.degree := by
  have hi' := congrArg (Nat.cast : ℕ → ℤ) hi
  have hj' := congrArg (Nat.cast : ℕ → ℤ) hj
  have hk' := congrArg (Nat.cast : ℕ → ℤ) hk
  rw [shift_formula, shift_formula] at hi' hj' hk'
  have hd : ((j : ℤ) - i) * (k - (i : ℤ)) * (k - (j : ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ hd
  linear_combination (j : ℤ) * k * (k - (j : ℤ)) * hi'
    - (i : ℤ) * k * (k - (i : ℤ)) * hj' + (i : ℤ) * j * (j - (i : ℤ)) * hk'

#print axioms exists_coprime_shifts
#print axioms degree_eq_of_three_shifts
end PrimeTwists.Elliptic.Specialize
