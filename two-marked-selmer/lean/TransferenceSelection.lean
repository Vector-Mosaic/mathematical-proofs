import Selection
import TransferenceApplied

/-! # Applying the common representative selection to the flag range -/

noncomputable section
namespace TwoMarked.Moving

open TwoMarked.Orbit TwoMarked.Flags TwoMarked.Exhaust
open Filter Topology Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {hq : 101 ≤ q} {F : ℕ → Finset Label} {C τ : ℝ}
variable {A : ℕ → Finset StrictPair}

/-- It suffices to discard a negligible subset of all classes, before
knowing which primes divide a given discriminant. -/
def Selection.flags (s : Selection A C τ) (h : ∀ᶠ N in atTop, shortPairs hq F N ⊆ A N) :
    FlagSelection hq F C τ where
  kept N := shortPairs hq F N ∩ s.kept N
  keep := Eventually.of_forall fun _ => inter_subset_left
  discard := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ s.discard
    filter_upwards [h] with N hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hN hx, fun hm => hn (mem_inter.mpr ⟨hx,hm⟩)⟩
  rep := s.rep
  unique := by
    filter_upwards [s.unique] with N he
    intro a ha b hb h'
    refine he a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 ⟨1,?_⟩
    rw [one_smul,h']
  bound := by
    filter_upwards [s.bound] with N hN
    exact fun a ha => hN a (mem_inter.mp ha).2
  nodal := by
    filter_upwards [s.nodal] with N hN
    exact fun a ha => hN a (mem_inter.mp ha).2
  opposite := by
    filter_upwards [s.opposite] with N hN
    exact fun a ha _ p _ => hN a (mem_inter.mp ha).2 p

theorem Selection.short (s : Selection A C τ)
    (h : ∀ᶠ N in atTop, shortPairs hq F N ⊆ A N)
    (hx : ∀ N, ∀ x ∈ F N, Frequency.residue q x ∈ Witness.splitGood q)
    {K : ℝ} (hK : 559872 ≤ K) (hC : 1 ≤ C) (hτ : 0 ≤ τ)
    (hc : 128*τ ≤ (1:ℝ)/7/17988) (hs : FlagSupports K) :
    negligible F count Moving.short := by
  have hk : 0 ≤ K := by linarith
  exact (s.flags h).negligible hx hC (by positivity) hτ hc (hs.small hK)

end TwoMarked.Moving

#print axioms TwoMarked.Moving.Selection.short
