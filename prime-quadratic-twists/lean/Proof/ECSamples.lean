import ECGoodOrbit
import ECAlgebraicFamily
import ECParamReduced

/-!
# The same images at the complex and finite places

We choose representatives and a basis for each ideal. The parametrization
is first evaluated on algebraic models, independently of the auxiliary prime.
Its complex images come from genuine period lattices with the level subgroup
annihilated by the specified ideal.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

open Canonical
open scoped NumberField
variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}
open Complex

structure Models (F : Domain) (τ : F.K →ₐ[ℚ] Tate.K) where
  ideals : F.Pic → F.A
  cls : ∀ i, ClassGroup.mk0 (ideals i) = i
  L : F.Pic → PeriodPair
  periods : ∀ i, Presents (complexType (F := F) τ) (ideals i) (L i)
  D : Family Tate.K F (cmType τ)
  comparison : ∀ i, ∃ e : Isogeny (L i).ellipticLatticeModel.toAffine
    ((D.base Tate.embedding).W i).toAffine, e.degree = 1 ∧
      Intertwines (F := F) (periodAction (periods i)) ((D.base Tate.embedding).action i) e

def models (τ : F.K →ₐ[ℚ] Tate.K) (hs : SplitField n F) : Models F τ := by
  have ex : Nonempty (Models F τ) := by
    obtain ⟨A,_,hA⟩ := choose_ideals F.K 1 (by decide)
    choose L hL using fun i => ideal_period (F := F) (complexType τ)
      (lt_trans hs.1 (by decide)) (A i)
    obtain ⟨D,hD⟩ := algebraic_family hs τ A (fun i => (hA i).1) L hL
    exact ⟨A,fun i => (hA i).1,L,hL,D,hD⟩
  exact ex.some

namespace Models
variable (A : Models F τ) (P : Parameter B n) (hs : SplitField n F)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (i : F.Pic) [NeZero n]

def sample (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (i : F.Pic) :
    Tate.Points B.model :=
  P.overQbar (A.D.W i)
    (unique_line (A.D.action i) hs (by exact_mod_cast NeZero.ne n) q).choose

theorem sample_spec : ∃ T : (A.D.W i).toAffine.Point, addOrderOf T = n ∧
    Line (F := F) (A.D.action i) q T ∧ P.overQbar (A.D.W i) T = A.sample P hs q i := by
  have h := unique_line (A.D.action i) hs (by exact_mod_cast NeZero.ne n) q
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,rfl⟩

theorem analytic :
    ∃ z : ℂ, addOrderOf ((A.L i).weierstrassPoint z) = n ∧
      (∀ a : 𝓞 F.K, q a = 0 → complexType (F := F) τ (a : F.K) * z ∈ (A.L i).lattice) ∧
      embed B (A.sample P hs q i) =
        P.value (A.L i).ellipticLatticeModel ((A.L i).weierstrassPoint z) := by
  obtain ⟨T,ht,lt,hT⟩ := A.sample_spec P hs q i
  obtain ⟨e,he,hl⟩ := A.comparison i
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨U,hu,lu,_⟩ := unique_line (periodAction (A.periods i)) hs hn q
  obtain ⟨z,rfl⟩ := (A.L i).weierstrassPoint_surjective U
  refine ⟨z,hu,?_,?_⟩
  · intro a ha
    apply (A.L i).weierstrassPoint_eq_zero_iff.mp
    rw [← periodAction_eval (A.periods i), lu a 0 (by simpa using ha), zero_smul]
  · obtain ⟨ht',lt'⟩ := A.D.base_line Tate.embedding ht lt
    have hu' := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) _ hu
    obtain ⟨k,hk,heq⟩ := unit_multiple hu' ht' (line_multiples _ hs hn q _ _ ht' hu' lt' (hl.maps lu))
    rw [← hT,P.overQbar_embed _ _ ht]
    refine (congrArg (P.value ((A.D.base Tate.embedding).W i)) heq).trans ?_
    exact (P.generator _ _ hu' k hk).trans (P.iso _ _ e he _ hu)

#print axioms analytic
end Models

end PrimeTwists.Elliptic.Specialize
