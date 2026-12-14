import ECSamples
import ECFromDeuring

/-!
# Specialization is a theorem for every rational parametrization

The exceptional integer is chosen from the charts before the ideal class,
the field or the auxiliary prime. It witnesses the one uniform exceptional
set needed in the argument.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

open Canonical
open scoped NumberField
variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

/-- Independently of any parametrization choose an embedding per field. -/
def embeddings : Canonical.Types :=
  fun F => IsAlgClosed.lift (R := ℚ) (S := F.K) (M := Tate.K)

namespace Parameter

variable (P : Parameter B n) [NeZero n]

def images (F : Domain) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (i : F.Pic) : Tate.Points B.model :=
  if h : SplitField n F then (models (embeddings F) h).sample P h q i else 0

theorem images_eq (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (i : F.Pic) :
    P.images F q i = (models (embeddings F) hs).sample P hs q i := dite_eq_left hs

end Parameter

instance conductorNeZero (B : ShortCurve) : NeZero (conductor B) := ⟨conductor_ne B⟩

/-- The input X consists of the values on the algebraic CM models. -/
def Parametrizes (B : ShortCurve) (P : Parameter B (conductor B)) (X : Images) : Prop :=
  ∀ (F : Domain), SplitField (conductor B) F →
    ∀ (q : 𝓞 F.K →ₐ[ℤ] ZMod (conductor B)) (i : F.Pic), X B F q i = P.images F q i

theorem specialization (P : Parameter B (conductor B)) {X : Images}
    (h : Parametrizes B P X) : SpecializationAt B embeddings X := by
  obtain ⟨b,hb,cover⟩ := spread_cover P.covers
  refine ⟨b,hb,?_⟩
  intro p hp s hc hn h3
  have hb' : (b : s.field) ≠ 0 :=
    fun hz => hp.out.coprime_iff_not_dvd.mp hc ((CharP.cast_eq_zero_iff s.field p b).mp hz)
  obtain ⟨v,hv⟩ := P.make_values s hn (cover s.field hb')
  refine ⟨v,?_⟩
  intro F hs _ g
  let A := models (embeddings F) hs
  let τ' := g.toAlgHom.comp (embeddings F)
  let D : Family Tate.K F (cmType τ') := A.D.base g.toAlgHom.toRingHom
  obtain ⟨R,hR⟩ := integral_family s h3 D hs
  refine ⟨R.fibre h3,?_⟩
  intro i q T ht lt
  obtain ⟨e,he,hi⟩ := hR i
  have hx := A.sample_spec P hs q i
  dsimp only
  rw [h F hs, P.images_eq hs]
  exact on_character P A.D hs i q _ hx s h3 hn g R e he hi v hv T ht lt

#print axioms specialization

end PrimeTwists.Elliptic.Specialize
