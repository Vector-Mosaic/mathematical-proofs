import PowerChoice
import ProjectionSelection

/-! # A power saving for the intermediate range

Both exceptional types are charged before the summation over primes.
The cost of discarded pairs is supplied by the choice of representatives.
For small discriminants we count the remaining tensors directly, and for
all other pairs we retain the exponent of the balanced projection estimate.
-/

noncomputable section
namespace TwoMarked.Power
open Finset Filter Orbit Flags Exhaust Moving
open scoped Classical

attribute [local irreducible] endpointDisc

private theorem normalize_projection {E : ℕ → Finset StrictPair} {δ L : ℝ}
    (hδ : 0 < δ)
    (he : ∀ᶠ N in atTop, ((E N).card:ℝ) / (Flags.size N)^8 ≤ L * Flags.size N^(-δ)) :
    Saves (fun N => ((E N).card:ℝ) / (Nat.nthRoot 12 N:ℝ)^8) := by
  have hl : 0 < max 1 L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨δ,max 1 L * 2^8,hδ,by positivity,?_⟩
  filter_upwards [size_tends.eventually (eventually_gt_atTop 0),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1),he] with N hh hn h
  calc
    _ ≤ ((E N).card:ℝ) / (Flags.size N)^8 * (2:ℝ)^8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (size_le N hn) _) (by positivity)
    _ ≤ max 1 L * Flags.size N^(-δ) * (2:ℝ)^8 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = _ := by rw [mul_right_comm]

variable {A : ℕ → Finset StrictPair} {C : ℝ} {m : ℕ} {u : Coverage.Quad m}

private theorem projection_small (s : Selection A C 0.00000001) (hC : 1 ≤ C) :
    Saves (fun N => ((s.smallPairs N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) := by
  let τ : ℝ := 0.00000001
  refine normalize_projection (E := s.smallPairs) (L := 72*(5*C)^15)
    (by norm_num [τ] : 0 < (1:ℝ)/7/100/24 - 60*τ) ?_
  filter_upwards [size_tends.eventually (eventually_ge_atTop 1),s.unique,s.bound]
    with N hH hi hb
  have hinj : Set.InjOn (s.rep N) ↑(s.smallPairs N) := by
    intro a ha b hb' he
    exact hi a (mem_filter.mp ha).1 b (mem_filter.mp hb').1 ⟨1,by rw [one_smul, he]⟩
  rw [← card_image_of_injOn hinj,neg_sub]
  apply Pencil.small_height _ hC hH (by norm_num [τ] : 0 ≤ τ)
    (by norm_num : (1:ℝ)/7/100 ≤ 12)
  · intro B hB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
    exact hb a (mem_filter.mp ha).1
  · intro B hB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp ha).2

private theorem projection_large (s : Selection A C 0.00000001) (hu : Witnessed u)
    (hA : ∀ N, ∀ a ∈ A N, a.1 ∈ unitFamily u N ∧ Moving.middle N a.1) :
    Saves (fun N => ((s.largePairs N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) := by
  let τ : ℝ := 0.00000001
  have hε : (0:ℝ) < 0.001 := by norm_num
  obtain ⟨K,hK,hcap⟩ := Projection.cap_bound hε
  refine normalize_projection (E := s.largePairs)
    (L := Projection.constantFactor C K Bidegree.dualConstant * Projection.summationCost)
    (by norm_num [τ] : 0 < 0.0028399 - 72*τ - 0.001) ?_
  have hpos : 0 < (1.499:ℝ)/100 - ((1:ℝ)/7/100/4+24*τ) := by norm_num [τ]
  have hk := ((tendsto_rpow_atTop hpos).comp size_tends).eventually
    (eventually_ge_atTop (2 * pairConstant C))
  filter_upwards [s.keep,s.label,s.bound,s.opposite,s.unique,hk,
    size_tends.eventually (eventually_gt_atTop 3)] with N hs hl hb ho hi hk' hN
  have hh : 1 ≤ Flags.size N := le_trans (by norm_num) hN.le
  have hh' := zero_lt_one.trans_le hh
  have hinj : Projection.InjectiveOn (s.largePairs N) (s.rep N) :=
    fun a ha b hb' _ => hi a (mem_filter.mp ha).1 b (mem_filter.mp hb').1
  have he : ∀ a ∈ s.largePairs N, Projection.Admissible u N 4 C τ a (s.rep N a) := by
    intro a ha
    obtain ⟨ha,hΔ⟩ := mem_filter.mp ha
    obtain ⟨hx,p,hp,hc,h₁,h₂⟩ := hA N a (hs ha)
    refine ⟨⟨hx,hl a ha,hb a ha⟩,p,⟨hp.1,h₁,h₂⟩,hp,hc,?_⟩
    obtain ⟨g,B',hd,he,hb'⟩ := ho a ha p hp
    have hd' : Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc (s.rep N a)| :=
      le_of_not_gt hΔ
    obtain ⟨g',B'',hd'',he',hr⟩ := bounded_pair hp.1.ne_zero hh' hd he (hb a ha) hb' hd'
    let : Fact p.Prime := ⟨hp.1⟩
    exact endpoint_of_transform hd'' he' hr
      (paired_scale hh (Projection.band h₁ h₂).1 hk')
  have h := Projection.total_estimate hu (by norm_num : (4:ℚ) ≠ 0)
    hinj he hK hε hcap (@Bidegree.dual_estimate) (by norm_num [τ]) hN
  apply (div_le_div_of_nonneg_right h (pow_nonneg hh'.le 8)).trans_eq
  rw [mul_div_assoc, ← Real.rpow_natCast (Flags.size N) 8, ← Real.rpow_sub hh',
    show (8:ℝ)-0.0028399+72*τ+0.001-↑(8:ℕ) = -(0.0028399-72*τ-0.001) by ring]

theorem middle {q : ℕ} [Fact q.Prime]
    (hq : 101 ≤ q) (hu : Witnessed u)
    (htest : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q)
    (hC : 1 ≤ C)
    (s : Selection (fun N => ((unitFamily u N).filter (Moving.middle N)).sigma (classes hq))
      C 0.00000001)
    (hcheap : Cheap s) :
    Saves (fun N => Moving.total (unitFamily u) Moving.count Moving.middle N /
      (Nat.nthRoot 12 N:ℝ)^8) := by
  have hl := projection_large s hu (fun N a ha => mem_filter.mp (mem_sigma.mp ha).1)
  refine (Saves.add hcheap ((projection_small s hC).add hl)).mono ?_
  filter_upwards [s.keep] with N hk
  rw [← add_div, ← Nat.cast_add, Selection.smallPairs, Selection.largePairs,
    card_filter_add_card_filter_not, ← add_div, ← Nat.cast_add,
    card_sdiff_add_card_eq_card hk, card_sigma, Nat.cast_sum, Moving.total]
  exact (congrArg (fun t : ℝ => t / (Nat.nthRoot 12 N : ℝ)^8)
    (sum_congr rfl (fun x hx => classes_card hq (htest N x (mem_filter.mp hx).1)))).symm.le

end TwoMarked.Power

#print axioms TwoMarked.Power.middle
