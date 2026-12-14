import ECGoodEnd
import ECPeriodFamily
import CMResidue
import IdealRepresentatives
import ECUnimodular

/-!
# One ideal family on the special fibre

Each homomorphism group in the family contains an isogeny of degree
prime to p. Use it for interpolation, including for the degree-p
inclusions that realize Frobenius. All maps commute on reduction by
uniqueness on torsion.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

open Canonical
open scoped NumberField
variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

structure IntegralFamily (s : Fibre B p) (F : Domain) (τ : F.K →ₐ[ℚ] Tate.K) where
  D : Family Tate.K F (cmType τ)
  [integ : ∀ i, (D.W i).IsIntegral s.v.valuationSubring]
  [ell : ∀ i, (integralModel s.v.valuationSubring (D.W i)).IsElliptic]

attribute [instance] IntegralFamily.integ IntegralFamily.ell

namespace IntegralFamily

variable (A : IntegralFamily s F τ) (hp : 3 < p)
abbrev model (i : F.Pic) : Good s where
  W := A.D.W i

private theorem bridge (j i : F.Pic) :
    ∃ g : (A.model j).Map (A.model i), p.Coprime g.degree := by
  obtain ⟨I,_,hI⟩ := choose_ideals F.K p (Fact.out : p.Prime).ne_zero
  obtain ⟨e,he,_⟩ := A.D.inclusion (I (j/i)) i j (by rw [(hI _).1,div_mul_cancel])
  exact ⟨Hom.ofIsogeny e,by rw [Hom.degree_ofIsogeny,he]; exact (hI _).2.symm⟩

include hp in
theorem map_isogeny {j i : F.Pic} (e : Isogeny (A.D.W j).toAffine (A.D.W i).toAffine) :
    ∃ u : (A.model j).SmallIso (A.model i), u.degree = e.degree ∧
      Good.Agrees (M := A.model j) (N := A.model i) (Hom.ofIsogeny e) (Hom.ofIsogeny u) := by
  obtain ⟨g,hg⟩ := A.bridge j i
  obtain ⟨r,hr,hd⟩ := Good.agrees hp (Hom.ofIsogeny e) g hg
  rw [Hom.degree_ofIsogeny] at hd
  obtain ⟨u,hu⟩ := (Hom.eq_zero_or_exists_ofIsogeny r).resolve_left
    (fun h => e.degree_pos.ne' (hd.trans ((Hom.degree_eq_zero_iff r).mpr h)))
  subst r
  rw [Hom.degree_ofIsogeny] at hd
  exact ⟨u,hd.symm,hr⟩

def fibre : Family s.field F (Canonical.residue s F τ) where
  W i := (A.model i).bar
  action i := ((A.model i).specializeEnd hp).comp (A.D.action i)
  type i := by
    ext1 z
    exact (A.model i).specialize_tangent hp (A.D.action i z) (liftIntegers s F τ z)
      (RingHom.congr_fun (A.D.type i) z).symm
  inclusion I i j hij := by
    obtain ⟨e,he,hc,hf⟩ := A.D.inclusion I i j hij
    obtain ⟨u,hu,ha⟩ := A.map_isogeny hp (j := j) (i := i) e
    refine ⟨u,hu.trans he,?_,?_⟩
    · intro z
      have hl := ((A.model i).end_agrees hp (A.D.action i z)).comp ha
      rw [hc z] at hl
      exact hl.unique (ha.comp ((A.model j).end_agrees hp (A.D.action j z)))
    · intro z hz hn
      obtain ⟨d,hd⟩ := hf z hz hn
      obtain ⟨w,_,hw⟩ := A.map_isogeny hp (j := i) (i := j) d
      refine ⟨w,?_⟩
      have hl := hw.comp ha
      rw [Hom.ofIsogeny_comp_ofIsogeny, ←hd, Hom.ofIsogeny_comp_ofIsogeny] at hl
      exact ((A.model j).end_agrees hp (A.D.action j z)).unique hl

include hp in
theorem reduce_line {i : F.Pic} {q : 𝓞 F.K →ₐ[ℤ] ZMod n}
    {T : (A.D.W i).toAffine.Point} (hn : p.Coprime n) (ht : addOrderOf T = n)
    (hl : Line (F := F) (A.D.action i) q T) :
    addOrderOf ((A.model i).red T) = n ∧
      Line (F := F) ((A.fibre hp).action i) q ((A.model i).red T) := by
  have ha : Away p T := ⟨n,hn,ht ▸ addOrderOf_nsmul_eq_zero T⟩
  refine ⟨(reduce_order s (W := A.D.W i) ha).trans ht,?_⟩
  intro z k hk
  exact ((A.model i).end_agrees hp (A.D.action i z) T ha).trans
    (by rw [hl z k hk, map_zsmul]; rfl)

#print axioms fibre
end IntegralFamily

end PrimeTwists.Elliptic.Specialize
