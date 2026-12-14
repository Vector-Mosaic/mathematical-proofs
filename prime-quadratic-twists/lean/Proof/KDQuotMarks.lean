import KDQuotCubic
import ECAway

/-!
# Lifts of the three distinct nonzero two-torsion points

Choose the points first on the special fibre so that distinctness
of their abscissas survives all subsequent coordinate comparisons.
-/

noncomputable section
namespace PrimeTwists.Descent.Quotient

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {q : ℕ} [Fact q.Prime] {s : Fibre B q}

private theorem three (W : WeierstrassCurve s.field) [W.IsElliptic] :
    ∃ P : Fin 3 → W.toAffine.Point,
      (∀ i, P i ≠ 0) ∧ (∀ i, P i + P i = 0) ∧ Function.Injective (fun i ↦ (P i).xCoord) := by
  let f := W.twoTorsionPolynomial
  have ha : f.a ≠ 0 := by
    change (4 : s.field) ≠ 0
    rw [show (4 : s.field) = 2 * 2 by norm_num]
    exact mul_ne_zero s.two_ne s.two_ne
  have hs : (f.toPoly.map (RingHom.id s.field)).Splits := IsAlgClosed.splits _
  have hc := Cubic.card_roots_of_discr_ne_zero ha hs
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic s.two_ne.isUnit)
  rw [Cubic.map_roots, Polynomial.map_id] at hc
  let e := (Finset.equivFinOfCardEq hc).symm
  let x : Fin 3 → s.field := fun i ↦ (e i).val
  have hx (i : Fin 3) : f.toPoly.IsRoot (x i) :=
    (Polynomial.mem_roots (Cubic.ne_zero_of_a_ne_zero ha)).mp
      (Multiset.mem_toFinset.mp (e i).property)
  choose y h hy using fun i ↦ (Point.isRoot_twoTorsionPolynomial_iff
    (W := W.toAffine) ⟨s.two_ne⟩ W.isUnit_Δ.ne_zero (x i)).mp (hx i)
  refine ⟨fun i ↦ Point.some (x i) (y i) (h i), fun i ↦ Point.some_ne_zero _, hy, ?_⟩
  simp only [Point.xCoord_some]
  exact Subtype.val_injective.comp e.injective

theorem marks (M : Good s) :
    ∃ U : Fin 3 → M.up, (∀ i, M.red (U i) ≠ 0) ∧ (∀ i, U i + U i = 0) ∧
      Function.Injective (fun i ↦ (M.red (U i)).xCoord) := by
  obtain ⟨P, hn, ht, hx⟩ := three (s := s) M.bar
  have hc : q.Coprime 2 := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    (fun hd ↦ s.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd))
  choose U hu he using fun i ↦ reduce_surjective s (W := M.W) hc (P i)
    (by rw [two_nsmul, ht])
  have hr (i) : M.red (U i) = P i := he i
  refine ⟨U, fun i ↦ (hr i).trans_ne (hn i), fun i ↦ by rw [← two_nsmul, hu], ?_⟩
  simpa only [hr] using (show Function.Injective (fun i ↦ (P i).xCoord) from hx)

/-- Two is a unit in the valuation ring at this fibre. -/
theorem half (s : Fibre B q) : ∃ d : s.v.valuationSubring, 2*d = 1 := by
  have h : IsUnit (2 : s.v.valuationSubring) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact s.two_ne)
  exact ⟨↑h.unit⁻¹, h.mul_val_inv⟩

end PrimeTwists.Descent.Quotient
