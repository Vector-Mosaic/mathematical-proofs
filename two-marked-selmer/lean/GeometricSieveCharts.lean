import GeometricSieveNormalization

/-!
# Congruences witnessed by a rational parametrization

A chart with d parameters provides the monic equations of the box
sieve even if the parameters of a reduced point are available only
over an extension of the prime field. The chart itself and all its
parameters can depend on the incidence under consideration.
-/

noncomputable section
open Algebra MvPolynomial
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {d k n : ℕ}

theorem away_trdeg (q : MvPolynomial (Fin d) ℤ) (hq : q ≠ 0) :
    Algebra.trdeg ℤ (Localization.Away q) = d := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors hq
  let := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away q) hm
  let := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective (Localization.Away q) hm)
  let := IsLocalization.isAlgebraic (Localization.Away q) (Submonoid.powers q)
  rw [← trdeg_add_eq ℤ (MvPolynomial (Fin d) ℤ),
      trdeg_eq_zero (R:=MvPolynomial (Fin d) ℤ), MvPolynomial.trdeg_of_isDomain]
  simp

/-- A chart sends the i-th coordinate to Fᵢ/q in the polynomial ring
    localized at q. -/
def chartHom (F : Fin n → MvPolynomial (Fin d) ℤ) (q : MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin n) ℤ →+* Localization.Away q :=
  (aeval (R:=ℤ) fun i =>
    algebraMap _ (Localization.Away q) (F i) * IsLocalization.Away.invSelf q).toRingHom

theorem chart_trdeg (F : Fin n → MvPolynomial (Fin d) ℤ) (q : MvPolynomial (Fin d) ℤ)
    (hq : q ≠ 0) :
    Algebra.trdeg ℤ (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker (chartHom F q)) ≤ d := by
  let φ : (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker (chartHom F q)) →ₐ[ℤ] Localization.Away q :=
    { (chartHom F q).kerLift with
      commutes' := fun x => by
        rw [← @Int.cast_id x, map_intCast, map_intCast]
        exact map_intCast (chartHom F q).kerLift x }
  exact (trdeg_le_of_injective φ
    (RingHom.kerLift_injective (chartHom F q))).trans_eq (away_trdeg q hq)

def onChart (F : Fin n → MvPolynomial (Fin d) ℤ) (q : MvPolynomial (Fin d) ℤ)
    (x : Fin n → ℤ) (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : CommRing K) (_ : CharP K p) (y : Fin d → K),
    IsUnit (aeval y q) ∧ ∀ i, (x i : K) * aeval y q = aeval y (F i)

theorem onChart.vanish {F : Fin n → MvPolynomial (Fin d) ℤ}
    {q : MvPolynomial (Fin d) ℤ} {x : Fin n → ℤ} {p : ℕ}
    (h : onChart F q x p) {Q : MvPolynomial (Fin n) ℤ} (hQ : chartHom F q Q = 0) :
    p ∣ (eval x Q).natAbs := by
  obtain ⟨K,hK,hp,y,hunit,he⟩ := h
  let ψ := (aeval (R:=ℤ) y).toRingHom
  let φ : Localization.Away q →+* K := IsLocalization.Away.lift q (g:=ψ) hunit
  have hcomp : (Int.castRingHom K).comp (eval x) = φ.comp (chartHom F q) := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, eval_C, RingHom.comp_apply]
      simp [chartHom]
    intro i
    rw [RingHom.comp_apply, eval_X, RingHom.comp_apply]
    have hmul := IsLocalization.Away.mul_invSelf (S:=Localization.Away q) q
    unfold chartHom
    change (x i : K) = φ (aeval (R:=ℤ) _ (X i))
    have hφ (a) : φ (algebraMap _ (Localization.Away q) a) = aeval y a :=
      IsLocalization.Away.lift_eq q (g:=ψ) hunit a
    rw [aeval_X, map_mul, hφ, ← he i, mul_assoc, ← hφ q,
        ← map_mul, hmul, map_one, mul_one]
  rw [← Int.natCast_dvd, ← CharP.intCast_eq_zero_iff K p]
  change (Int.castRingHom K).comp (eval x) Q = 0
  rw [hcomp, RingHom.comp_apply, hQ, map_zero]

/-- One projection works over every residue field and every extension
    where the common chart denominator is invertible. -/
theorem chart_projection (F : Fin (d+k) → MvPolynomial (Fin d) ℤ)
    (q : MvPolynomial (Fin d) ℤ) (hq : q ≠ 0) :
    ∃ (b : Fin d → Fin (d+k) → ℤ) (z : Fin k → Fin (d+k) → ℤ)
      (P : Fin k → Polynomial (MvPolynomial (Fin d) ℤ)),
      Function.Injective (fun x => (coords b x, coords z x)) ∧
      (∀ i, (P i).Monic) ∧
      ∀ x p, onChart F q x p → ∀ i,
        p ∣ ((P i).map (eval (coords b x)) |>.eval (coords z x i)).natAbs := by
  obtain ⟨b,z,P,hi,hm,hP⟩ :=
    linearNormalization (d:=d) (k:=k) _ (chart_trdeg F q hq)
  refine ⟨b,z,P,hi,hm,?_⟩
  intro x p h i
  rw [← eval_liftEquation]
  exact h.vanish (RingHom.mem_ker.mp (hP i))

/-- Uniform estimate with a rational chart in place of the coordinate
    ring dimension. A polynomial parametrization uses q = 1. -/
theorem chart_sieve (F : Fin (d+k) → MvPolynomial (Fin d) ℤ)
    (q : MvPolynomial (Fin d) ℤ) (hq : q ≠ 0) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M : ℕ, 0 < U → 0 < M →
      ∀ s : Finset (Fin (d+k) → ℤ), (∀ x ∈ s, (∀ j, (x j).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ onChart F q x p) →
      (s.card:ℝ) ≤ C * ((U:ℝ)^(d+k) / (M:ℝ)^(k-1) + (U:ℝ)^(d+1)) := by
  let I := RingHom.ker (chartHom F q)
  have h : Algebra.trdeg ℤ (MvPolynomial (Fin (d+k)) ℤ ⧸ Ideal.span (I : Set (MvPolynomial (Fin (d+k)) ℤ))) ≤ d := by
    rw [Ideal.span_eq]
    exact chart_trdeg F q hq
  obtain ⟨C,hC,hb⟩ := sieveOfDimension _ h hk
  refine ⟨C,hC,?_⟩
  intro U M hU hM s hs
  apply hb U M hU hM
  intro x hx
  obtain ⟨hsize,p,hp,hpM,hx⟩ := hs x hx
  exact ⟨hsize,p,hp,hpM,fun _ hQ => hx.vanish (RingHom.mem_ker.mp hQ)⟩

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.chart_projection
#print axioms TwoMarked.GeometricSieve.chart_sieve
