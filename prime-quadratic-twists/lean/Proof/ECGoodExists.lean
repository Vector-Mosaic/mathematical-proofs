import ECGoodModel
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Good reduction from an integral invariant

A short model with coefficients −3u, −2v, where u³ = j and v² = j − 1728,
has discriminant 1728². This construction works also at j = 0 and j = 1728
and does not require a discrete valuation.
-/

noncomputable section

namespace PrimeTwists.Elliptic.Specialize

open TauCeti Isogeny WeierstrassCurve
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

private theorem unit_1728 (s : Fibre B p) (hp : 3 < p) : s.v 1728 = 1 := by
  have prime : p.Prime := Fact.out
  have hc : Nat.Coprime p 1728 := by
    rw [show 1728 = 2^6 * 3^3 by decide]
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.pow_right <;>
      rw [prime.coprime_iff_not_dvd] <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa using Tate.nat_unit_of_coprime s.v s.above hc

theorem good_exists (s : Fibre B p) (hp : 3 < p)
    (W : WeierstrassCurve Tate.K) [W.IsElliptic] (hj : s.v W.j ≤ 1) :
    ∃ M : Good s, ∃ e : Isogeny W.toAffine M.W.toAffine, e.degree = 1 := by
  have ht := unit_1728 s hp
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.j (n := 3) (by decide)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (W.j - 1728) (n := 2) (by decide)
  have hu' : s.v u ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg zero_le (show 3 ≠ 0 by decide), ← map_pow, hu]
    exact hj
  have hv' : s.v v ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg zero_le (show 2 ≠ 0 by decide), ← map_pow, hv]
    exact s.v.map_sub_le hj ht.le
  let X : WeierstrassCurve Tate.K := ⟨0, 0, 0, -3*u, -2*v⟩
  have hΔ : X.Δ = 1728^2 := by
    calc
      X.Δ = 1728 * (u^3 - v^2) := by
        simp only [X, Δ, b₂, b₄, b₆, b₈]
        ring
      _ = 1728^2 := by rw [hu, hv]; ring
  have : X.IsElliptic := by rw [isElliptic_iff, hΔ]; norm_num
  have : X.IsIntegral s.v.valuationSubring := by
    refine ⟨⟨⟨0, 0, 0, -3 * ⟨u, hu'⟩, -2 * ⟨v, hv'⟩⟩, ?_⟩⟩
    ext <;> simp only [X, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_zero, map_mul, map_neg, map_ofNat] <;> rfl
  have : (integralModel s.v.valuationSubring X).IsElliptic := by
    rw [isElliptic_iff, (Valuation.valuationSubring.integers s.v).isUnit_iff_valuation_eq_one,
        integralModel_Δ_eq, hΔ, map_pow, ht, one_pow]
  have hc : X.c₄ = 144*u := by simp only [X, c₄, b₂, b₄]; ring
  have heq : W.j = X.j := by
    rw [j_eq X, hΔ, hc, mul_pow, hu]
    ring
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq W X heq
  exact ⟨{ W := X }, variableChangeIsogeny C hC, degree_variableChangeIsogeny _ _⟩

#print axioms good_exists

end PrimeTwists.Elliptic.Specialize
