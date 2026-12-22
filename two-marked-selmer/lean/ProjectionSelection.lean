import ProjectionCount
import Selection

/-!
# Converting opposite endpoints into the strict middle summand

We discard small discriminants by counting *tensors*, before fixing
a prime. On the complement the change of basis to the opposite
endpoint is sufficiently short to give four balanced lines.
-/
noncomputable section
namespace TwoMarked.Moving
open Finset Filter Topology Orbit Flags Exhaust
open scoped Classical

attribute [local irreducible] endpointDisc

namespace Selection

variable {A : ℕ → Finset StrictPair} {C τ : ℝ}

private def small (N : ℕ) (B : Mat ℤ) :=
  |endpointDisc B| < Flags.size N^(12 - (1:ℝ)/7/100)

def smallPairs (s : Selection A C τ) (N : ℕ) :=
  (s.kept N).filter fun a => small N (s.rep N a)

def largePairs (s : Selection A C τ) (N : ℕ) :=
  (s.kept N).filter fun a => ¬ small N (s.rep N a)

theorem small_limit (s : Selection A C τ) (hC : 1 ≤ C)
    (hτ : 0 < τ) (ht : τ ≤ 0.00000001) :
    Tendsto (fun N : ℕ => ((s.smallPairs N).card : ℝ)/(Nat.nthRoot 12 N:ℝ)^8)
      atTop (𝓝 0) := by
  let δ : ℝ := (1:ℝ)/7/100/24 - 60*τ
  have hδ : 0 < δ := by unfold δ; linarith only [ht]
  have h := ((tendsto_rpow_neg_atTop hδ).comp size_tends).const_mul
    (72 * (5*C)^15 * (2:ℝ)^8)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1), s.unique, s.bound]
      with N hH hn hi hb
  have hh := zero_lt_one.trans_le hH
  have hi' : Set.InjOn (s.rep N) ↑(s.smallPairs N) := by
    intro a ha b hb' he
    exact hi a (mem_filter.mp ha).1 b (mem_filter.mp hb').1 ⟨1,by rw [one_smul, he]⟩
  have hsmall := Pencil.small_height ((s.smallPairs N).image (s.rep N)) hC hH hτ.le
    (by norm_num : (1:ℝ)/7/100 ≤ 12)
    (by
      intro B hB
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
      exact hb a (mem_filter.mp ha).1)
    (by
      intro B hB
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
      exact (mem_filter.mp ha).2)
  rw [card_image_of_injOn hi'] at hsmall
  change _ ≤ 72*(5*C)^15 * (2:ℝ)^8 * (Flags.size N)^(-δ)
  calc
    _ ≤ ((s.smallPairs N).card : ℝ) / (Flags.size N)^8 * (2:ℝ)^8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (size_le N hn) _) (by positivity)
    _ ≤ 72 * (5*C)^15 * Flags.size N^(60*τ - (1:ℝ)/7/100/24) * (2:ℝ)^8 :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by rw [show 60*τ - (1:ℝ)/7/100/24 = -δ by unfold δ; abel, mul_right_comm]

variable {m : ℕ} {u : Coverage.Quad m}

private theorem large_admissible (s : Selection A C τ) (ht : τ ≤ 0.00000001)
    (hA : ∀ N, ∀ a ∈ A N, a.1 ∈ unitFamily u N ∧ middle N a.1) :
    ∀ᶠ N in atTop, ∀ a ∈ s.largePairs N,
      Projection.Admissible u N 4 C τ a (s.rep N a) := by
  have hpos : 0 < (1.499:ℝ)/100 - ((1:ℝ)/7/100/4+24*τ) := by linarith only [ht]
  have hk := ((tendsto_rpow_atTop hpos).comp size_tends).eventually
    (eventually_ge_atTop (2 * pairConstant C))
  filter_upwards [s.keep,s.label,s.bound,s.opposite,hk,
    size_tends.eventually (eventually_ge_atTop (1:ℝ))] with N hs hl hb ho hk' hh
  intro a ha
  obtain ⟨ha,hΔ⟩ := mem_filter.mp ha
  obtain ⟨hx,p,hp,hc,h₁,h₂⟩ := hA N a (hs ha)
  refine ⟨⟨hx,hl a ha,hb a ha⟩,p,⟨hp.1,h₁,h₂⟩,hp,hc,?_⟩
  obtain ⟨g,B',hd,he,hb'⟩ := ho a ha p hp
  have hd' : Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc (s.rep N a)| :=
    le_of_not_gt hΔ
  obtain ⟨g',B'',hd'',he',hr⟩ := bounded_pair hp.1.ne_zero (zero_lt_one.trans_le hh)
    hd he (hb a ha) hb' hd'
  let : Fact p.Prime := ⟨hp.1⟩
  exact endpoint_of_transform hd'' he' hr
    (paired_scale hh (Projection.band h₁ h₂).1 hk')

theorem large_limit (s : Selection A C τ) (hu : Witnessed u)
    (hτ : 0 < τ) (ht : τ ≤ 0.00000001)
    (hA : ∀ N, ∀ a ∈ A N, a.1 ∈ unitFamily u N ∧ middle N a.1) :
    Tendsto (fun N : ℕ => ((s.largePairs N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8)
      atTop (𝓝 0) := by
  apply Projection.middle_limit hu s.largePairs s.rep (M := 4) (C := C) (by norm_num)
    hτ.le (by linarith only [ht]) (large_admissible s ht hA)
  filter_upwards [s.unique] with N hi
  exact fun a ha b hb _ => hi a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

theorem middle_pairs_limit (s : Selection A C τ) (hu : Witnessed u)
    (hC : 1 ≤ C) (hτ : 0 < τ) (ht : τ ≤ 0.00000001)
    (hA : ∀ N, ∀ a ∈ A N, a.1 ∈ unitFamily u N ∧ middle N a.1) :
    Tendsto (fun N : ℕ => ((A N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8)
      atTop (𝓝 0) := by
  have h := s.discard.add ((s.small_limit hC hτ ht).add (s.large_limit hu hτ ht hA))
  rw [zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [s.keep] with N hk
  rw [← add_div, ← Nat.cast_add, smallPairs, largePairs, card_filter_add_card_filter_not,
    ← add_div, ← Nat.cast_add, card_sdiff_add_card_eq_card hk]

theorem middle_negligible {q : ℕ} [Fact q.Prime]
    (hq : 101 ≤ q) (hu : Witnessed u)
    (htest : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q)
    (hC : 1 ≤ C) (hτ : 0 < τ) (ht : τ ≤ 0.00000001)
    (s : Selection (fun N => ((unitFamily u N).filter (middle N)).sigma (classes hq)) C τ) :
    negligible (unitFamily u) count middle := by
  refine (s.middle_pairs_limit hu hC hτ ht
    (fun N a ha => mem_filter.mp (mem_sigma.mp ha).1)).congr' ?_
  filter_upwards with N
  rw [card_sigma, Nat.cast_sum, total]
  exact congrArg (fun t : ℝ => t / (Nat.nthRoot 12 N : ℝ)^8)
    (sum_congr rfl (fun x hx => classes_card hq (htest N x (mem_filter.mp hx).1)))

end Selection

end TwoMarked.Moving
#print axioms TwoMarked.Moving.Selection.middle_negligible

