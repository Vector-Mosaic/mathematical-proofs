module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite quotient classes and lower proportions among primes

The topological step of §6 selects an entire conjugacy class in a finite quotient.
The counting lemmas apply once a positive density for that class is supplied.
-/

namespace PrimeTwists

/-- Quotient conjugacy uses a lift of the conjugating element in the original group. -/
theorem isConj_quotient_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g x : G) :
    IsConj (g : G ⧸ N) (x : G ⧸ N) ↔ ∃ h : G, (h * g * h⁻¹)⁻¹ * x ∈ N := by
  rw [isConj_iff, QuotientGroup.exists_mk]
  exact exists_congr fun h => QuotientGroup.eq (a := h * g * h⁻¹) (b := x)

/-- The preimage of the conjugacy class of the image of g in some finite
quotient lies entirely inside the given open conjugation-invariant set. -/
theorem class_inside {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U : Set G) (hOpen : IsOpen U)
    (hStable : ∀ g h : G, g ∈ U → h * g * h⁻¹ ∈ U) (g : G) (hg : g ∈ U) :
    ∃ N : Subgroup G, ∃ _normal : N.Normal, IsOpen (N : Set G) ∧ N.FiniteIndex ∧
      ∀ x : G, (∃ h : G, (h * g * h⁻¹)⁻¹ * x ∈ N) → x ∈ U := by
  have ho : IsOpen ((fun y : G => g * y) ⁻¹' U) :=
    hOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ho (by simpa using hg)
  refine ⟨N.toSubgroup, N.isNormal', N.isOpen', N.toSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  rintro x ⟨h, hx⟩
  have hy : g⁻¹ * (h⁻¹ * x * h) ∈ N.toSubgroup := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      N.isNormal'.conj_mem' _ hx h
  have hu : g * (g⁻¹ * (h⁻¹ * x * h)) ∈ U := hN hy
  rw [mul_inv_cancel_left] at hu
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hStable _ h hu

open Filter
open scoped Topology

/-- Number of primes p ≤ n with property P. -/
noncomputable def primeCount (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Nat.primesLE n).filter P).card

/-- A fixed positive fraction of all primes up to every sufficiently large cutoff
satisfy P. This only asks for a lower bound on the relative density. -/
def PrimeProportion (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (Nat.primeCounting n : ℝ) ≤ (primeCount P n : ℝ)

/-- A positive limit of the relative prime counts gives the required lower bound. -/
theorem PrimeProportion.of_tendsto {P : ℕ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (fun n : ℕ => (primeCount P n : ℝ) / Nat.primeCounting n) atTop (𝓝 δ)) :
    PrimeProportion P := by
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hd.eventually_const_lt (half_lt_self hδ),
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with n hn hp
  exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp hn.le

private theorem primeCount_le_add {P Q : ℕ → Prop} (S : Finset ℕ)
    (h : ∀ p, Nat.Prime p → P p → Q p ∨ p ∈ S) (n : ℕ) :
    primeCount P n ≤ primeCount Q n + S.card := by
  classical
  have hsub : (Nat.primesLE n).filter P ⊆ (Nat.primesLE n).filter Q ∪ S := by
    intro p hmem
    obtain ⟨hpn, hpp⟩ := Finset.mem_filter.mp hmem
    rcases h p (Nat.prime_of_mem_primesLE hpn) hpp with hq | hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpn, hq⟩)
    · exact Finset.mem_union_right _ hs
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem PrimeProportion.mono {P Q : ℕ → Prop} (hp : PrimeProportion P)
    (h : ∀ p, Nat.Prime p → P p → Q p) : PrimeProportion Q := by
  obtain ⟨c, hc, hP⟩ := hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [hP] with n hn
  apply hn.trans
  apply Nat.cast_le.mpr
  simpa using primeCount_le_add (P := P) (Q := Q) ∅
    (fun p hpn hpp => Or.inl (h p hpn hpp)) n

/-- An arbitrary finite set of exceptions can be discarded. -/
theorem PrimeProportion.erase {P : ℕ → Prop} (hp : PrimeProportion P) (S : Finset ℕ) :
    PrimeProportion (fun p => P p ∧ p ∉ S) := by
  classical
  obtain ⟨c, hc, hP⟩ := hp
  have hπ : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hP, hπ.eventually (eventually_ge_atTop (2 * S.card / c))] with n hn hlarge
  let Q := fun p => P p ∧ p ∉ S
  have hcub : primeCount P n ≤ primeCount Q n + S.card := by
    apply primeCount_le_add
    intro p _ hpp
    by_cases hs : p ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨hpp, hs⟩
  have hreal : (primeCount P n : ℝ) ≤ (primeCount Q n : ℝ) + S.card := by
    exact_mod_cast hcub
  change c / 2 * (Nat.primeCounting n : ℝ) ≤ (primeCount Q n : ℝ)
  linarith only [hn, hreal, (div_le_iff₀ hc).mp hlarge]

#print axioms isConj_quotient_iff
#print axioms class_inside
#print axioms PrimeProportion.of_tendsto
#print axioms PrimeProportion.mono
#print axioms PrimeProportion.erase

end PrimeTwists
