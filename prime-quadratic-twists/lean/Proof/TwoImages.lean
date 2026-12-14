import ECOneMap
import TwoSum
import ConductorThirtyTwo
import FivePoint
import CommonImages

/-!
# The class sum for the explicit rational parametrization has infinite order
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

open Canonical Elliptic.Specialize
open scoped NumberField

private theorem comparison {F : Domain} (hd : NumberField.discr F.K = -15)
    {n : ℕ} [NeZero n] (hn : n = 32) (hs : SplitField n F)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (χ : F.Pic →* ℤˣ)
    (hχ : ∀ I : F.A, Ideal.absNorm I.val = 2 → χ (ClassGroup.mk0 I) = -1)
    (P : Parameter E n)
    (he : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      P.value W T = image32 W T) :
    (embed E (∑ i, (χ i : ℤ) • P.images F q i)).xCoord = 5/4 := by
  subst n
  let A := models (embeddings F) hs
  choose T ht hl hT using fun i => A.sample_spec P hs q i
  let D := A.D.base Tate.embedding
  let U : ∀ i, (D.W i).toAffine.Point :=
    fun i => (T i).mapAlong Tate.embedding Tate.embedding.injective
  have hu (i) : addOrderOf (U i) = 32 ∧ Line (F := F) (D.action i) q (U i) :=
    A.D.base_line Tate.embedding (ht i) (hl i)
  have eq : embed E (∑ i, (χ i : ℤ) • P.images F q i) =
      ∑ i, (χ i : ℤ) • image32 (D.W i) (U i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, P.images_eq hs]
    change (χ i : ℤ) • embed E (A.sample P hs q i) = _
    rw [← hT, P.overQbar_embed _ _ (ht i), he]
    rfl
  rw [eq]
  exact sum15 hd hs q D U (fun i => (hu i).1) (fun i => (hu i).2) χ hχ

private theorem level_map (n : ℕ) (h : n = 32) :
    ∃ P : Parameter E n, ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      P.value W T = image32 W T := by
  subst n
  exact ⟨param32,fun _ _ _ => rfl⟩

/-- The explicit rational map at the conductor of E. -/
def parametrization : Parameter E (conductor E) := (level_map _ conductor_eq).choose

theorem seed_coordinate (S : Sheet E (-3) 5) :
    (embed E (S.value parametrization.system)).xCoord = 5/4 := by
  have hd : NumberField.discr S.F.K = -15 := S.disc.trans (by decide)
  have hs : SplitField (conductor E) S.F := by
    rw [SplitField,S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  have hχ (I : S.F.A) (hi : Ideal.absNorm I.val = 2) : S.genus (ClassGroup.mk0 I) = -1 := by
    apply Units.ext
    rw [S.genus_apply _ (by rw [hi]; decide), hi]
    rw [Nat.cast_ofNat,kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
    decide
  unfold Sheet.value Sheet.points
  rw [parametrization.system_eq]
  exact comparison hd conductor_eq hs S.quotient S.genus hχ parametrization
    (level_map _ conductor_eq).choose_spec

theorem seed_projection (S : Sheet E (-3) 5) :
    addOrderOf (S.project parametrization.system) = 0 :=
  five_seed _ (seed_coordinate S)

#print axioms seed_coordinate
#print axioms seed_projection

end PrimeTwists.Congruent
