import FCConj
import FCIdeal
import FCDual

/-!
# Reflection on class-indexed images

With the convention ℂ/𝔞, complex conjugation replaces the class of 𝔞
by its inverse. The source of the cyclic isogeny to ℂ/conj(𝔞) has
class [I][𝔞]⁻¹. Its target mark is killed by the conjugate level ideal.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Canonical Elliptic.Specialize Complex
open scoped Classical NumberField WeierstrassCurve ComplexConjugate

/-- The lattice reflection identity induces reflection about a single translation
point on all sheets, independently of the choice of genus factors. -/
theorem Reflects.reflected {B : ShortCurve} {P : Parameter B (conductor B)} {s : ℤˣ}
    (h : Reflects P s) : Reflected P s := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, ?_⟩
  intro D d S I hk hn i
  have hs : SplitField (conductor B) S.F := by
    rw [SplitField, S.disc]
    exact ⟨S.h.imag, S.h.split⟩
  have hneg : NumberField.discr S.F.K < 0 := lt_trans hs.1 (by decide)
  let ι := complexType (F := S.F) (embeddings S.F)
  let A := models (embeddings S.F) hs
  let j := ClassGroup.mk0 I * i⁻¹
  have values (k : S.F.Pic) : S.points P.system k = A.sample P hs S.quotient k := by
    rw [Sheet.points, P.system_eq, P.images_eq hs]
  rw [values i, values j]
  obtain ⟨v, hv, hvI, hval⟩ := A.analytic P hs S.quotient i
  obtain ⟨z, hz, hzI, hzval⟩ := A.analytic P hs S.quotient j
  -- The chosen model for i need not use the conjugate basis of any other model.
  obtain ⟨M, hM⟩ := ideal_period (F := S.F) ι hneg (bar ι hneg (A.ideals i))
  have hc (x : ℂ) : x ∈ (A.L i).lattice ↔ conj x ∈ M.lattice := by
    rw [A.periods i x, hM]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨barAut ι hneg a, (bar_mem ι hneg _ a).mpr ha, barAut_apply ι hneg a⟩
    · rintro ⟨b, hb, he⟩
      obtain ⟨a, rfl⟩ := (barAut ι hneg).surjective b
      refine ⟨a, (bar_mem ι hneg _ a).mp hb, ?_⟩
      exact (conj : ℂ →+* ℂ).injective ((barAut_apply ι hneg a).symm.trans he)
  obtain ⟨hw, hwval⟩ := conjugate_value P (A.L i) M hc v hv (A.sample P hs S.quotient i) hval
  have hclass : ClassGroup.mk0 (A.ideals j) =
      ClassGroup.mk0 I * ClassGroup.mk0 (bar ι hneg (A.ideals i)) := by
    rw [A.cls, bar_class, A.cls]
  have hker (a : 𝓞 S.F.K) (ha : a ∈ I.val) : S.quotient a = 0 := by
    rw [hk] at ha
    exact ha
  have hLz : ∀ a ∈ I.val, ι (a : S.F.K) * z ∈ (A.L j).lattice :=
    fun a ha => hzI a (hker a ha)
  -- Conjugation carries the kernel condition on v to the conjugate ideal.
  have hMw : ∀ b ∈ (bar ι hneg I).val, ι (b : S.F.K) * conj v ∈ M.lattice := by
    intro b hb
    obtain ⟨a, rfl⟩ := (barAut ι hneg).surjective b
    have ha := hvI a (hker a ((bar_mem ι hneg I a).mp hb))
    have he : ι ((barAut ι hneg a : 𝓞 S.F.K) : S.F.K) = conj (ι (a : S.F.K)) :=
      barAut_apply ι hneg a
    rw [he, ← map_mul]
    exact (hc _).mp ha
  -- Both marked kernels now belong to one pair of dual cyclic isogenies.
  obtain ⟨u, hu, hi, huz, hnw⟩ :=
    period_dual (F := S.F) (A.periods j) hM hclass (bar_mul ι hneg I) hLz hMw
  rw [hn] at hi hnw
  rw [hwval, hzval]
  exact hR (A.L j) M u z (conj v) hu hi hz hw huz hnw

#print axioms Reflects.reflected

end PrimeTwists.ModularMap
