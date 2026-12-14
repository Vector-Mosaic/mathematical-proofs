import SIRLines
import SITTransitive
import KDGoodGal
import KDFibre
import ECGoodEnd
import ECInertSS

/-!
# Full projective inertia at a large inert prime

For a fixed CM equation, only finitely many primes obstruct good reduction
or containment of inertia in the chosen open subgroup. The CM action
specializes and forces supersingularity at inert primes. All nonzero
p-torsion points are then formal, so inertia is transitive on their
x-coordinates. The bound is independent of the other auxiliary primes.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Descent Canonical Elliptic Elliptic.Specialize Filter TateReduction
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve NumberField

variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

/-- At good inert reduction the whole geometric p-torsion specializes to zero. -/
private theorem formal_at_inert (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hi : legendreSym p (NumberField.discr F.K) = -1)
    {E : ShortCurve} (s : Fibre E p)
    [(D.W 1).IsIntegral s.v.valuationSubring]
    [(integralModel s.v.valuationSubring (D.W 1)).IsElliptic]
    (P : (D.W 1).toAffine.Point) (ht : p • P = 0) (hne : P ≠ 0) :
    1 < s.v P.xCoord := by
  let M : Good s := { W := D.W 1 }
  have hss := inert_ss ((M.specializeEnd hp).comp (D.action 1)) hs.2.1 hi
  have hz : M.red P = 0 := by
    by_contra h
    have hkill : p • M.red P = 0 := by rw [← map_nsmul, ht, map_zero]
    exact prime_ne_char hss _ (addOrderOf_eq_prime hkill h)
  exact ((Point.reductionHom_eq_zero_iff s.v P).mp hz).resolve_left hne

/-- The principal numbering has every displacement on inertia. The threshold
depends on the fixed CM equation and subgroup, before selecting any pair of primes. -/
theorem eventually_full (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (H : Subgroup GQ) (ho : IsOpen (H : Set GQ))
    (hW : ∀ u : H, (D.W 1).map u.val.toRingHom = D.W 1) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], legendreSym p (NumberField.discr F.K) = -1 →
      ∀ δ : H →* Multiplicative (ZMod (p+1)), Numbered (D.W 1) δ → FullRotation δ := by
  obtain ⟨A,hA⟩ := eventually_inr_mem H ho
  obtain ⟨B,hB⟩ := eventually_atTop.mp (good_at_large (D.W 1))
  -- The auxiliary rational curve supplies the chosen place to the specialization API.
  obtain ⟨C,hC⟩ := canonical_fibre_away ⟨0,1,by norm_num⟩
  refine ⟨A + B + C + 3, ?_⟩
  intro p hp hprime hi δ hn
  have hin := hA p (by omega)
  obtain ⟨hint,hgood⟩ := hB p (by omega)
  obtain ⟨s,hv⟩ := hC p (by omega)
  have hform (P : (D.W 1).toAffine.Point) (ht : p • P = 0) (hne : P ≠ 0) :
      1 < valuation p P.xCoord := by
    have hsub : s.v.valuationSubring = (valuation p).valuationSubring := by
      ext x
      exact hv.le_one_iff_le_one
    have hmod : ∃ _ : (D.W 1).IsIntegral s.v.valuationSubring,
        (integralModel s.v.valuationSubring (D.W 1)).IsElliptic := by
      rw [hsub]
      exact ⟨hint,hgood⟩
    obtain ⟨_,_⟩ := hmod
    apply lt_of_not_ge
    intro he
    exact (formal_at_inert D hs (by omega) hi s P ht hne).not_ge (hv.le_one_iff_le_one.mpr he)
  refine numbered_full hW hin ?_ hn
  intro P Q ht ht' hne hne'
  exact inr_xCoord_transitive (hprime.out.odd_of_ne_two (by omega))
    (fun g hg => hW ⟨g, hin g hg⟩) P Q ht ht' (hform P ht hne) (hform Q ht' hne')

#print axioms eventually_full

end PrimeTwists.ShaProof
