import PowerChoice
import TransferenceSelection

/-! # A power saving for the short range

The pointwise incidence estimate saves H^(-1/(7·35976)) on the retained
classes. The complement is charged to the common exceptional set before
the short-range prime is chosen.
-/
noncomputable section
open Filter Finset
open scoped Classical
namespace TwoMarked.Power
open Orbit Flags Moving

variable {q : ℕ} [Fact q.Prime] {hq : 101 ≤ q} {F : ℕ → Finset Label} {C : ℝ}

attribute [local irreducible] endpointDisc

private theorem retained_flags (s : FlagSelection hq F C 0.00000001)
    {I : ℝ} (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hI : ∀ᶠ N in atTop, Incidence1499 (primes N) balancedFlags (Flags.size N) (1/7) I) :
    Saves (fun N => ((s.kept N).card : ℝ) / (Nat.nthRoot 12 N:ℝ)^8) := by
  let β : ℝ := 1/7
  let τ : ℝ := 0.00000001
  let L := 72*(5*C)^15 + transferenceConstant C I
  have hl : 0 < L := add_pos_of_pos_of_nonneg (by positivity) (constant_nonneg hC hi)
  refine ⟨β/35976,L*2^8,by unfold β; norm_num,by positivity,?_⟩
  have hd : 0 < β/100 - (β/100/4 + 24*τ) := by norm_num [β,τ]
  have hk := ((tendsto_rpow_atTop hd).comp size_tends).eventually
    (eventually_ge_atTop (2 * pairConstant C))
  filter_upwards [size_tends.eventually (eventually_ge_atTop 1),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1),hk,hI,s.unique,s.bound,s.second]
    with N hH hN hk' hi' hu hb he
  have hh : 0 < Flags.size N := zero_lt_one.trans_le hH
  let E := (s.kept N).image (s.rep N)
  have hb' (B) (hB : B ∈ E) : ∀ i j, |(B i j : ℝ)| ≤ radius C τ N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    exact hb x hx
  have h := medium_count (primes N) E hH hC hi (by norm_num [β] : 0 < β)
    (by norm_num [β]) (by norm_num [τ] : 0 ≤ τ) (by norm_num [β,τ])
    (primes_geometry N) hi' hk' hb' he
  rw [← card_image_of_injOn hu]
  calc
    _ ≤ (E.card:ℝ) / (Flags.size N)^8 * (2:ℝ)^8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (size_le N hN) _) (by positivity)
    _ ≤ L * (Flags.size N)^(-β/35976) * (2:ℝ)^8 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [neg_div,mul_right_comm]

/-- Apply the short-range sieve to strict classes on a fixed split cylinder.
The exponent lost by discarding classes may be smaller than the incidence
exponent, so we combine them using the smaller of the two. -/
theorem short {A : ℕ → Finset StrictPair} (s : Selection A C 0.00000001)
    (hcheap : Cheap s) (h : ∀ᶠ N in atTop, shortPairs hq F N ⊆ A N)
    (hx : ∀ N, ∀ x ∈ F N, Frequency.residue q x ∈ Witness.splitGood q)
    {K : ℝ} (hK : 559872 ≤ K) (hC : 1 ≤ C) (hs : FlagSupports K) :
    Saves (fun N => Moving.total F Moving.count Moving.short N / (Nat.nthRoot 12 N:ℝ)^8) := by
  let t := s.flags h
  have hk : 0 ≤ K := by linarith
  have ht := retained_flags t hC (by positivity) (hs.small hK)
  refine (Saves.add hcheap ht).mono ?_
  filter_upwards [h,t.keep] with N hN ht'
  rw [← card_shortPairs hq F N (hx N),← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have hd : shortPairs hq F N \ t.kept N ⊆ A N \ s.kept N := by
    intro a ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hN hm,fun h' => hn (mem_inter.mpr ⟨hm,h'⟩)⟩
  exact (card_sdiff_add_card_eq_card ht').symm.le.trans
    (Nat.add_le_add_right (card_le_card hd) _)

end TwoMarked.Power

#print axioms TwoMarked.Power.short
