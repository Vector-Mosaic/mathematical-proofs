import PrimeComponent

/-!
# Obtaining one geometric seed from classical statements

For the positive-rank assertion the height test is used once, before
a reduction prime has been chosen. No claim about the analytic rank
of a prime twist is needed here. Both choices of the fixed factor
must be available for the same seed, so closure under interchanging
the factors is explicit.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve OrderTate
open ComplexAdic

variable {B : ShortCurve} {δ d : ℤ} {C : CMCollection}

/-- Only the lifting assertion at the curve in use. -/
def LocalLifts (B : ShortCurve) (C : CMCollection) : Prop :=
  ∀ (δ d : ℤ), HeegnerPair (conductor B) δ d →
    ∀ Y : ClassPoint B δ d, C B δ d Y →
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime (conductor B) → 3 < p →
      ∃ M : ReductionModel (conductor B) δ s, HasLifting C Y M

theorem lifts_of_local (r : LocalLifts B C)
    (h : HeegnerPair (conductor B) δ d) (Y : ClassPoint B δ d) (hc : C B δ d Y) :
    Lifts (conductor B) Y := by
  obtain ⟨b,hb,hl⟩ := r δ d h Y hc
  refine ⟨b,hb,?_⟩
  intro p hp s hp' hN h3
  obtain ⟨T,hT⟩ := hl p s hp' hN h3
  refine ⟨T,?_⟩
  intro m e hm he hi F
  obtain ⟨U,hU⟩ := hT m e hm he hi F
  refine ⟨U,?_,hU.initial⟩
  intro l hl
  obtain ⟨X,_,ha⟩ := hU.all_levels l hl
  exact ⟨X,trivial,ha⟩

theorem lifts_of_reduction (r : ReductionInput conductor C)
    (h : HeegnerPair (conductor B) δ d) (Y : ClassPoint B δ d) (hc : C B δ d Y) :
    Lifts (conductor B) Y :=
  lifts_of_local (r.lift B) h Y hc

/-- The collection admits the very same images and representatives
with the order of the two discriminants reversed. -/
def Reversible (C : CMCollection) : Prop :=
  ∀ (B : ShortCurve) (δ d : ℤ), HeegnerPair (conductor B) δ d → 2 < d.natAbs →
    ∀ Y : ClassPoint B δ d, C B δ d Y → C B d δ (mirror Y)

/-- The entire input needed for a fixed curve. Each of the two lifting
conditions concerns one ordering of the same class sum. -/
def HasSeed (B : ShortCurve) : Prop :=
  ∃ (n : ℕ) (δ d : ℤ), n ≠ 0 ∧ HeegnerPair n δ d ∧ 2 < d.natAbs ∧
    ∃ Y : ClassPoint B δ d, addOrderOf Y.point = 0 ∧ Lifts n Y ∧ Lifts n (mirror Y)

theorem positive_of_seed (hnf : NewformInput embedding) (h : HasSeed B) :
    PositiveClass B := by
  obtain ⟨_,_,_,hn,he,hb,Y,hY,hl,hr⟩ := h
  exact positive_from_pair hnf hn he hb Y hY hl hr

/-- Only one use of the formula, at the first pair of discriminants.
The square class at 2 assures both absolute discriminants exceed four. -/
theorem initial_pair (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor C)
    (split : Seed.SplitNonvanishing conductor) (height : Rankin.HeightFormula conductor C)
    (E : ShortCurve) :
    ∃ D d : ℤ, conductor E ≠ 0 ∧ HeegnerPair (conductor E) D d ∧ 2 < d.natAbs ∧
      ∃ Y : ClassPoint E D d, C E D d Y ∧ addOrderOf Y.point = 0 := by
  obtain ⟨w, hw⟩ := newform.signs
  obtain ⟨L, hL, hFE⟩ := hw.modular.exists_L
  let M := 8 * conductor E * conductor E.negTwist
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (hFE E).1.ne')
    (hFE E.negTwist).1.ne'
  have h8 : 8 ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have he := Nat.primeFactors_mono
    (dvd_mul_of_dvd_left (dvd_mul_left (conductor E) 8) (conductor E.negTwist)) hM
  have hneg := Nat.primeFactors_mono (dvd_mul_left (conductor E.negTwist) (8 * conductor E)) hM
  obtain ⟨P⟩ := PairedFamily.exists hL hFE (hw.modular.rootRule (fun _ => rfl))
    (split.split hw.modular (fun _ => rfl) L hL) E hM h8 he hneg (a:=1) ⟨1,0,by simp⟩
  have hB : P.B = E := by
    rcases P.hB with ⟨_,h⟩ | ⟨hs,_⟩
    · exact h
    · have hr := P.adjusted
      rw [hs,Units.val_neg,Units.val_one] at hr
      exact False.elim ((by decide : ¬ ((-1 : ℤ) * 1 ≡ 1 [ZMOD 4])) hr)
  have hb : 2 < (P.d P.m₀).natAbs := by
    rw [P.d_abs]
    have hl := P.localSeed.1.eq
    have hg := P.large
    omega
  obtain ⟨Y,hY⟩ := reduction.seed _ _ _ P.seed_pair
  have hz := (P.criterion (height.grossZagier hw (fun _ => rfl) L hL) P.m₀_ne
    P.seed_pair Y hY).mpr P.seed_derivative
  rw [← hB]
  exact ⟨_,_,(hFE P.B).1.ne',P.seed_pair,hb,Y,hY,hz⟩

theorem one_seed (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor C) (rev : Reversible C)
    (split : Seed.SplitNonvanishing conductor) (height : Rankin.HeightFormula conductor C)
    (E : ShortCurve) : HasSeed E := by
  obtain ⟨D,d,hn,h,hb,Y,hY,hz⟩ := initial_pair newform reduction split height E
  exact ⟨conductor E, D, d, hn, h, hb, Y, hz, lifts_of_reduction reduction h Y hY,
    lifts_of_reduction reduction (reverse_pair h hb) (mirror Y) (rev _ _ _ h hb Y hY)⟩

#print axioms positive_of_seed
#print axioms one_seed
end PrimeTwists.Varying
