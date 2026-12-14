module

public import PrimeTwists.RootFormula

@[expose] public section

/-!
# From split nonvanishing to the order of a twist

The external statement specifies a nonzero value or derivative for one
positive discriminant split at a finite set of primes. In the derivative
case modularity and splitting force the central value to vanish.
-/

namespace PrimeTwists.Seed

/-- The split-discriminant consequence of Bump–Friedberg–Hoffstein.
The sign belongs to the original curve's functional equation. -/
def SplitNonvanishing (N : ShortCurve → ℕ) : Prop :=
  ∀ (F : ShortCurve) (f : ℂ → ℂ) (s : ℤˣ), Continues F f → FunctionalEquation f (N F) s →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → 2 ∈ T → (N F).primeFactors ⊆ T →
      ∃ (b : ℕ) (hb : (b : ℚ) ≠ 0) (g : ℂ → ℂ),
        1 < b ∧ Squarefree b ∧ localClass T 1 b ∧ Continues (F.twist b hb) g ∧
          (s = 1 → g 1 ≠ 0) ∧ (s = -1 → deriv g 1 ≠ 0)

/-- Only primes in the finite set impose splitting conditions. Uniqueness of
continuation transfers the nonvanishing to any family of elliptic series. -/
theorem SplitNonvanishing.split {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}
    (h : SplitNonvanishing N) (hm : ModularInput N w)
    (hN : ∀ E : ShortCurve, N E = Ideal.absNorm (E.model.algorithmicConductor ℤ))
    (L : ShortCurve → ℂ → ℂ) (hL : ∀ E, Continues E (L E)) : BFHSplitInput N w L := by
  obtain ⟨L₀, h₀, hFE⟩ := hm.exists_L
  intro F T h2 hNT
  let S := T.filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have h2S : 2 ∈ S := Finset.mem_filter.mpr ⟨h2, Nat.prime_two⟩
  have hNS : (N F).primeFactors ⊆ S :=
    fun _ hp => Finset.mem_filter.mpr ⟨hNT hp, Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨b, hb, g, hbig, hsq, hsplit, hg, hval, hder⟩ :=
    h F (L₀ F) (w F) (h₀ F) (hFE F) S hS h2S hNS
  have hT : localClass T 1 b :=
    ⟨hsplit.1, fun p hp hprime => hsplit.2 p (Finset.mem_filter.mpr ⟨hp, hprime⟩) hprime⟩
  refine ⟨b, hb, hbig, hsq, hT, (hL _).analyticAt 1, ?_⟩
  rw [(hL _).unique hg]
  rcases Int.units_eq_one_or (w F) with hs | hs
  · simpa [minimumRank, hs] using (hg.analyticAt 1).analyticOrderAt_eq_zero.mpr (hval hs)
  · let _ : NeZero (N F) := ⟨(hFE F).1.ne'⟩
    have hb' : ((b : ℤ) : ℚ) ≠ 0 := by simpa only [Int.cast_natCast] using hb
    have hw : (w (F.twist b hb) : ℤ) = (w F : ℤ) := by
      simpa only [Int.cast_natCast, Int.sign_natCast_of_ne_zero (by omega : b ≠ 0),
        mul_one] using (hm.rootRule hN F).restrict.on_squares hNS b hb'
          (Int.squarefree_natAbs.mp hsq) hsplit
    have ht := hFE (F.twist b hb)
    rw [(h₀ _).unique hg] at ht
    have hz := ht.center_zero (by norm_num [hw, hs, minimumRank])
    simpa [minimumRank, hs] using (simple_zero_iff (hg.analyticAt 1)).mpr ⟨hz, hder hs⟩

#print axioms SplitNonvanishing.split

end PrimeTwists.Seed
