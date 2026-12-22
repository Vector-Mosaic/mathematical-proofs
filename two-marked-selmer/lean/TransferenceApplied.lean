import TransferenceClasses
import IncidenceSurface

/-! # The flag contribution to the weighted large-prime tail -/

noncomputable section
namespace TwoMarked.Moving
open TwoMarked.Orbit TwoMarked.Flags TwoMarked.Exhaust TwoMarked.Incidence
open Filter Topology Finset
open scoped Classical

/-- The two small-box supports at the radius required for the upper
endpoint. The third, the surface contribution, is supplied in Lean. -/
def FlagSupports (K : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ T ≤ p ∧ (p : ℝ) < 2*T) →
    Nonempty (Chart.LowerPatterns Q balancedFlags (T^((1:ℝ)/3+1/35976)) (1/35976) K)

theorem FlagSupports.small {K : ℝ} (h : FlagSupports K) (hK : 559872 ≤ K) :
    ∀ᶠ N in atTop, Incidence1499 (primes N) balancedFlags (Flags.size N) (1/7) (K*(9*K+2)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/7)).comp size_tends
  filter_upwards [size_tends.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop (max 16 a))] with N hH hT
  apply from_patterns (primes N) balancedFlags hH (by norm_num)
    (by linarith : 81 ≤ K) (fun _ hp => (mem_primes.mp hp).1)
  intro T h₁ _ Q hQ hq
  have hp (p) (h : p ∈ Q) := (mem_primes.mp (hQ h)).1
  obtain ⟨c⟩ := ha T ((le_max_right 16 a).trans (hT.trans h₁)) Q
    (fun p m => ⟨hp p m,hq p m⟩)
  refine ⟨Chart.complete ((le_max_left 16 a).trans (hT.trans h₁))
    (fun p m => ⟨hp p m,(hq p m).1⟩) ?_ hK c⟩
  intro p m x hx
  let : Fact p.Prime := ⟨hp p m⟩
  exact mem_balancedFlags.mp hx

/-- The exact flag input in WeightedRanges for any witnessed cylinder.
The geometric inputs are the two small-box supports (IncidenceConclusion)
and the integral representatives (MaskSelection). -/
theorem short_of_orbits {m : ℕ} {u : Coverage.Quad m} (hu : Witnessed u)
    {K C τ : ℝ} (hK : 559872 ≤ K) (hC : 1 ≤ C) (hτ : 0 ≤ τ)
    (hc : 128*τ ≤ (1:ℝ)/7/17988) (hs : FlagSupports K)
    (ho : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ hq : 101 ≤ q,
      (∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q) →
      Nonempty (OrbitSelection hq (unitFamily u) C τ)) :
    negligible (unitFamily u) count short := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have hx : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q :=
    fun N x h' => (h N x h').1
  obtain ⟨s⟩ := ho q hq hx
  have hk : 0 ≤ K := by linarith
  exact s.flags.negligible hx hC (by positivity) hτ hc (hs.small hK)

end TwoMarked.Moving

#print axioms TwoMarked.Moving.short_of_orbits

