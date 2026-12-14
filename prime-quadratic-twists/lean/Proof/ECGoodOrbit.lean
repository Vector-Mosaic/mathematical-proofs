import ECFamilyReduce
import ECFamilyJ
import ECGoodExists
import ECFamilyIso
import ECFamilyMap
import ECLevelSplit
import ECParamAlgebraic

/-!
# Good models and the marked point on a conjugate family

Use the same embedding over the algebraic closure for every ideal, and
conjugate the labelled action before choosing integral equations.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

open Canonical
open scoped NumberField
variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

theorem integral_family (s : Fibre B p) (hp : 3 < p)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F) :
    ∃ A : IntegralFamily s F τ, ∀ i, ∃ φ : Isogeny (D.W i).toAffine (A.D.W i).toAffine,
      φ.degree = 1 ∧ Intertwines (F := F) (D.action i) (A.D.action i) φ := by
  have h2 : s.v (2 : Tate.K) = 1 := by
    have hn : p.Coprime 2 := ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr
      (fun h => (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) h))
    simpa using (Tate.int_unit_of_coprime s.v s.above (d := 2) hn)
  choose M e he using fun i => good_exists s hp (D.W i) (D.bounded_j hs s.v h2 i)
  obtain ⟨D',hW,hφ⟩ := D.transport (fun i => (M i).W) e he
  have hin (i) : (D'.W i).IsIntegral s.v.valuationSubring := by rw [hW]; infer_instance
  have hel (i) : (integralModel s.v.valuationSubring (D'.W i)).IsElliptic := by
    have aux : ∀ (U : WeierstrassCurve Tate.K) [U.IsIntegral s.v.valuationSubring],
        U = (M i).W → (integralModel s.v.valuationSubring U).IsElliptic := by
      rintro U _ rfl
      exact (M i).smooth
    exact aux _ (hW i)
  exact ⟨{ D := D' },hφ⟩

theorem on_character [NeZero n] (P : Parameter B n)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (i : F.Pic) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (X : Tate.Points B.model)
    (hX : ∃ T : (D.W i).toAffine.Point, addOrderOf T = n ∧
      Line (F := F) (D.action i) q T ∧ P.overQbar (D.W i) T = X)
    (s : Fibre B p) (hp : 3 < p) (hc : p.Coprime n)
    (g : GQ) (A : IntegralFamily s F (g.toAlgHom.comp τ))
    (e : Isogeny ((D.base g.toAlgHom.toRingHom).W i).toAffine (A.D.W i).toAffine)
    (he : e.degree = 1)
    (hg : Intertwines (F := F) ((D.base g.toAlgHom.toRingHom).action i) (A.D.action i) e)
    (v : Values n s) (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (R : ((A.fibre hp).W i).toAffine.Point) (hr : addOrderOf R = n)
    (hl : Line (F := F) ((A.fibre hp).action i) q R) :
    v.atPair ((A.fibre hp).W i) R = s.red (Tate.act B.model g X) := by
  obtain ⟨T,ht,lt,rfl⟩ := hX
  obtain ⟨ht',lt'⟩ := D.base_line g.toAlgHom.toRingHom ht lt
  have hu := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) _ ht'
  have lu := hg.maps lt'
  obtain ⟨hz,lz⟩ := A.reduce_line hp hc hu lu
  have hn : (n : s.field) ≠ 0 :=
    fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc ((CharP.cast_eq_zero_iff s.field p _).mp h)
  obtain ⟨k,hk,rfl⟩ := unit_multiple hz hr
    (line_multiples _ hs hn q _ _ hr hz hl lz)
  refine (v.generator _ _ hz k hk).trans ?_
  exact (hv (A.model i) _ hu).trans (congrArg s.red
    ((P.overQbar_iso _ _ e he _ ht').trans (P.overQbar_galois (D.W i) T ht g)))

#print axioms integral_family
#print axioms on_character

end PrimeTwists.Elliptic.Specialize
