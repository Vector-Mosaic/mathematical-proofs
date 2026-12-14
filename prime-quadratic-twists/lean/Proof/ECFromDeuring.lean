import ECMass
import ECDeuring
import ECLevelInert
import ECLevelSplit

/-!
# From ordinary reductions to the common level correspondence

The single family of reductions gives the two specializations.
At split primes use the conjugate input points. At inert primes one
fixed CM type suffices. The lifting theorem follows by descent.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti
open scoped Classical NumberField WeierstrassCurve

variable {B : ShortCurve} {τ : Canonical.Types} {X : Images}

theorem SpecializationAt.cm (h : SpecializationAt B τ X) : CMAt B τ X := by
  obtain ⟨b,hb,hl⟩ := h
  refine ⟨b,hb,?_⟩
  intro p hp s hc hn h3
  let _ : NeZero (conductor B) := ⟨conductor_ne B⟩
  have hN : ((conductor B) : s.field) ≠ 0 := fun hz =>
    hp.out.coprime_iff_not_dvd.mp hn ((CharP.cast_eq_zero_iff s.field p _).mp hz)
  obtain ⟨v,hv⟩ := hl p s hc hn h3
  refine ⟨v,?_,?_⟩
  · intro F hs hi
    have hz : (NumberField.discr F.K : ZMod p) ≠ 0 := fun h0 =>
      (show (-1 : ℤ) ≠ 0 by decide) (hi.symm.trans ((legendreSym.eq_zero_iff p _).mpr h0))
    obtain ⟨D,hY⟩ := hv F hs hz 1
    have he (x : Tate.Points B.model) : Tate.act B.model 1 x = x := by
      have hu := Tate.act_mul B.model 1 1 x
      rw [one_mul] at hu
      exact (Tate.act B.model 1).injective hu.symm
    simp only [he] at hY
    exact (D.deuring h3 hs hi (Mass.connected s.field p h3)).with_level hN hs hn _ hY
  · intro F hs hi q g
    rw [kroneckerSym_eq_legendreSym _ p (by omega)] at hi
    have hz : (NumberField.discr F.K : ZMod p) ≠ 0 := fun h0 =>
      one_ne_zero (hi.symm.trans ((legendreSym.eq_zero_iff p _).mpr h0))
    obtain ⟨D,hY⟩ := hv F hs hz g
    exact level_split hN hs hY q

theorem Specialization.cm (h : Specialization τ X) : CM τ X :=
  fun B => (h B).cm

#print axioms SpecializationAt.cm
#print axioms Specialization.cm
end PrimeTwists.Elliptic
