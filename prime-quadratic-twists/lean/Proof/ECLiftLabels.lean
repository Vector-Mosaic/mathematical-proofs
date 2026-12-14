import ECReductions
import ECCompose
import ECUnimodular
import ECStabilizer

/-!
# The ideal class of an action with level

Forget the subgroup and use the ordinary lifting theorem at one fixed
tangent character. If the ideal class and the level character agree,
the resulting isomorphism of curves also preserves the subgroup.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable {ρ : 𝓞 F.K →+* K} {D : Family K F ρ}

abbrev Oriented (P : Pair K n) (F : Domain) (ρ : 𝓞 F.K →+* K) :=
  {a : 𝓞 F.K →+* P.R // P.differential.comp a = ρ}

namespace Deuring
variable (H : Deuring D) (P Q : Pair K n) (a : Oriented P F ρ) (b : Oriented Q F ρ)

abbrev underlying (P : Pair K n) (a : Oriented P F ρ) :=
  (level P.T).subtype.comp a.val

def index : F.Pic := (H.lift P.W P.ss (underlying P a) a.property).exists.choose

theorem spec :
    ∃ e : Isogeny P.W.toAffine (D.W (H.index P a)).toAffine, e.degree = 1 ∧
      Intertwines (F := F) (underlying P a) (D.action (H.index P a)) e :=
  (H.lift P.W P.ss (underlying P a) a.property).exists.choose_spec

theorem iff_iso :
    H.index P a = H.index Q b ↔
    ∃ e : Isogeny P.W.toAffine Q.W.toAffine, e.degree = 1 ∧
      Intertwines (F := F) (underlying P a) (underlying Q b) e := by
  obtain ⟨e,he,he'⟩ := H.spec Q b
  constructor
  · intro h
    have hi := H.spec P a
    rw [h] at hi
    obtain ⟨d,hd,hd'⟩ := hi
    exact ⟨e.dual.comp d, by rw [degree_comp,degree_dual,he,hd,one_mul],
      hd'.trans (he'.inverse he)⟩
  · rintro ⟨d,hd,hd'⟩
    exact (H.lift P.W P.ss (underlying P a) a.property).unique (H.spec P a)
      ⟨e.comp d, by rw [degree_comp,he,hd,one_mul], hd'.trans he'⟩

theorem line :
    Line (F := F) (underlying P a) (P.onLevel.comp a.val).toIntAlgHom P.T :=
  fun z k hz => (P.subgroup (a.val z) k).mp hz

variable [NeZero n] [IsAlgClosed K]

theorem mapped (hn : (n : K) ≠ 0) (hs : SplitField n F)
    (he : (P.onLevel.comp a.val).toIntAlgHom = (Q.onLevel.comp b.val).toIntAlgHom)
    (e : Isogeny P.W.toAffine Q.W.toAffine) (hd : e.degree = 1)
    (hi : Intertwines (F := F) (underlying P a) (underlying Q b) e) :
    ∃ k : ℤ, (Hom.ofIsogeny e).pointMap P.T = k • Q.T := by
  have hl := hi.maps (line P a)
  rw [he] at hl
  exact line_multiples _ hs hn _ _ _
    (preserved_order e (by rw [hd]; exact Nat.coprime_one_left n) P.T P.ht) Q.ht hl (line Q b)

theorem pair_eq (hn : (n : K) ≠ 0) (hs : SplitField n F)
    (he : (P.onLevel.comp a.val).toIntAlgHom = (Q.onLevel.comp b.val).toIntAlgHom)
    (hi : H.index P a = H.index Q b) : Pair.Equivalent P Q := by
  obtain ⟨e,he',hi'⟩ := (H.iff_iso P Q a b).mp hi
  exact ⟨e,he',mapped P Q a b hn hs he e he' hi'⟩

theorem same (hn : (n : K) ≠ 0) (hs : SplitField n F) (b : Oriented P F ρ) :
    ((P.onLevel.comp a.val).toIntAlgHom = (P.onLevel.comp b.val).toIntAlgHom ∧
     H.index P a = H.index P b) ↔
      ∃ u : P.Rˣ, ∀ z, a.val z = (u : P.R) * b.val z * ↑u⁻¹ := by
  rw [← conjugacy (F := F), H.iff_iso]
  constructor
  · rintro ⟨hq, e,hd,hi⟩
    exact ⟨e,hd,hi,mapped P P a b hn hs hq e hd hi⟩
  · rintro ⟨e,hd,hi,hl⟩
    refine ⟨?_,e,hd,hi⟩
    obtain ⟨u,hu⟩ := (conjugacy (F := F) P a.val b.val).mp ⟨e,hd,hi,hl⟩
    apply AlgHom.ext
    intro z
    change P.onLevel (a.val z) = P.onLevel (b.val z)
    rw [hu, map_mul, map_mul, mul_comm (P.onLevel (u : P.R)), mul_assoc,
      ← map_mul, Units.mul_inv, map_one, mul_one]

end Deuring

#print axioms Deuring.iff_iso
#print axioms Deuring.same
end PrimeTwists.Elliptic
