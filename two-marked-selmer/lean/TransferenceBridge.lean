import TransferenceHeight
import TransferenceMoving

/-! # Recovering the strict summand from bounded integral representatives -/

noncomputable section
namespace TwoMarked.Moving
open TwoMarked.Orbit TwoMarked.Flags TwoMarked.Exhaust
open Filter Topology Finset
open scoped Classical

def radius (C τ : ℝ) (N : ℕ) := C * Flags.size N ^ ((1:ℝ)/2+4*τ)

attribute [local irreducible] endpointDisc

/-- Distinct bounded integer tensors. The low-discriminant loss, all
entry bounds and the choice of integer height normalization are proved
in this branch. -/
theorem tensors (E : ℕ → Finset (Mat ℤ)) {C I τ : ℝ}
    (hC : 1 ≤ C) (hi : 0 ≤ I) (hτ : 0 ≤ τ)
    (hc : 128*τ ≤ (1:ℝ)/7/17988)
    (hI : ∀ᶠ N in atTop, Incidence1499 (primes N) balancedFlags (Flags.size N) (1/7) I)
    (hb : ∀ᶠ N in atTop, ∀ B ∈ E N, ∀ i j, |(B i j : ℝ)| ≤ radius C τ N)
    (he : ∀ᶠ N in atTop, ∀ B ∈ E N,
      Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc B| →
        HasOpposite (primes N) B (radius C τ N)) :
    Tendsto (fun N : ℕ => ((E N).card : ℝ) / (Nat.nthRoot 12 N : ℝ)^8) atTop (𝓝 0) := by
  let β : ℝ := 1/7
  let K := 72*(5*C)^15 + transferenceConstant C I
  have ht := ((tendsto_rpow_neg_atTop (by unfold β; norm_num : 0 < β/35976)).comp
    size_tends).const_mul (K*2^8)
  rw [mul_zero] at ht
  have hd : 0 < β/100 - (β/100/4+24*τ) := by unfold β; linarith
  have hk := ((tendsto_rpow_atTop hd).comp size_tends).eventually
    (eventually_ge_atTop (2 * pairConstant C))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1), hk, hI, hb, he]
      with N hH hN hk' hi' hb' he'
  have hh : 0 < Flags.size N := by linarith
  have h := medium_count (primes N) (E N) hH hC hi (by norm_num : (0:ℝ) < 1/7)
    (by norm_num) hτ hc (primes_geometry N) hi' hk' hb' he'
  change _ ≤ K * (2:ℝ)^8 * (Flags.size N)^(-(β/35976))
  calc
    _ ≤ ((E N).card : ℝ) / (Flags.size N)^8 * (2:ℝ)^8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (size_le N hN) _) (by positivity)
    _ ≤ (K * (Flags.size N)^(-β/35976)) * (2:ℝ)^8 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [neg_div]; ring

/-- Geometric data for each surviving short-range strict class. Large
primes dividing c₄ are among the dismissed exceptions. The other primes
must admit a second bounded representative, only for the upper part of
the discriminant range. The estimate concerns the number of discarded
classes directly, without an unweighted-to-weighted inference. -/
structure FlagSelection {q : ℕ} [Fact q.Prime] (hq : 101 ≤ q)
    (F : ℕ → Finset Label) (C τ : ℝ) where
  kept : ℕ → Finset StrictPair
  keep : ∀ᶠ N in atTop, kept N ⊆ shortPairs hq F N
  discard : Tendsto (fun N => (((shortPairs hq F N \ kept N).card : ℝ) /
    (Nat.nthRoot 12 N : ℝ)^8)) atTop (𝓝 0)
  rep : ℕ → StrictPair → Mat ℤ
  unique : ∀ᶠ N in atTop, Set.InjOn (rep N) (kept N)
  bound : ∀ᶠ N in atTop, ∀ x ∈ kept N, ∀ i j, |(rep N x i j : ℝ)| ≤ radius C τ N
  nodal : ∀ᶠ N in atTop, ∀ x ∈ kept N, ∀ p, square N x.1 p → ¬ p ∣ (model x.1).c₄.natAbs
  opposite : ∀ᶠ N in atTop, ∀ x ∈ kept N,
    Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc (rep N x)| →
      ∀ p ∈ primes N, square N x.1 p → ∃ (g : Fin 4 → Orbit.Small ℤ) (B' : Mat ℤ),
        (∀ i, |(g i).det| = p) ∧ transform g (rep N x) = (p : ℤ)^2 • B' ∧
          (∀ i j, |(B' i j : ℝ)| ≤ radius C τ N)

variable {q : ℕ} [Fact q.Prime] {hq : 101 ≤ q} {F : ℕ → Finset Label} {C τ : ℝ}

theorem FlagSelection.second (s : FlagSelection hq F C τ) :
    ∀ᶠ N in atTop, ∀ B ∈ (s.kept N).image (s.rep N),
      Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc B| →
        HasOpposite (primes N) B (radius C τ N) := by
  filter_upwards [s.keep, s.nodal, s.opposite] with N hk hn ho
  intro B hB hΔ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  have hshort : short N x.1 := (mem_filter.mp (mem_sigma.mp (hk hx)).1).2
  obtain ⟨p,hs,hp⟩ := hshort
  have hp' := hp.resolve_right (hn x hx p hs)
  have hm := mem_primes.mpr ⟨hs.1,hs.2.1,hp'⟩
  exact ⟨p,hm,hs.1,ho x hx hΔ p hm hs⟩

/-- This conclusion is exactly the flag component of the weighted
range theorem for every split cylinder. -/
theorem FlagSelection.negligible {I : ℝ} (s : FlagSelection hq F C τ)
    (hx : ∀ N, ∀ x ∈ F N, Frequency.residue q x ∈ Witness.splitGood q)
    (hC : 1 ≤ C) (hi : 0 ≤ I) (hτ : 0 ≤ τ)
    (hc : 128*τ ≤ (1:ℝ)/7/17988)
    (hI : ∀ᶠ N in atTop, Incidence1499 (primes N) balancedFlags (Flags.size N) (1/7) I) :
    negligible F count short := by
  have ht := tensors (fun N => (s.kept N).image (s.rep N)) hC hi hτ hc hI
    (by
      filter_upwards [s.bound] with N hb
      intro B hB
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
      exact hb x hx) s.second
  have h := s.discard.add ht
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [s.keep, s.unique] with N hk hu
  rw [← card_shortPairs hq F N (hx N), ← add_div, card_image_of_injOn hu, ← Nat.cast_add,
    card_sdiff_add_card_eq_card hk]

end TwoMarked.Moving

#print axioms TwoMarked.Moving.tensors

#print axioms TwoMarked.Moving.FlagSelection.negligible

