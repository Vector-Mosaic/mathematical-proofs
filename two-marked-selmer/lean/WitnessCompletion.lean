import Mathlib

/-! Transport of the local index across the two presentations of ℚₚ. -/

noncomputable section
open WeierstrassCurve IsDedekindDomain
open scoped Classical WeierstrassCurve
namespace TwoMarked.Witness

lemma index_doubles {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (nsmulAddMonoidHom (α := G) 2).range.index =
      (nsmulAddMonoidHom (α := H) 2).range.index := by
  have h : AddSubgroup.map (e : G →+ H) (nsmulAddMonoidHom (α := G) 2).range =
      (nsmulAddMonoidHom (α := H) 2).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨e y,by simp⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨e.symm y,rfl⟩,by simp⟩
  rw [← AddSubgroup.index_map_equiv _ e,h]

def place (p : ℕ) [h : Fact p.Prime] : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p,h.out⟩

lemma place_span (p : ℕ) [h : Fact p.Prime] :
    (place p).asIdeal = Ideal.span {(p : ℤ)} := by
  change Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ).symm
    (Ideal.span {(p : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton,map_natCast]

lemma place_finite (p : ℕ) [Fact p.Prime] : Finite (ℤ ⧸ (place p).asIdeal) := by
  rw [place_span]
  exact Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv

end TwoMarked.Witness
