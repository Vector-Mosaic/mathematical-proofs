import ComparisonAdelicTheorem

/-! # The global upper bound

The occupied irreducible orbits form a subcount of the finite weighted
lattice sum. Distribute the excess of the latter evenly over the labels.
It is nonnegative and its total makes the main term exactly that sum.
An orbit missing from the averaging packet is charged at unit cost.
-/
noncomputable section
open Filter Topology Finset
namespace TwoMarked.Mask
open Coverage Glue Comparison Comparison.Tensor

def packet (k : ℕ → ℕ) : UpperBound.Sieve IntegralOrbit RationalOrbit where
  window := fun P _ => W 0 P
  cusp := fun _ N _ => missing k N
  extra := fun P N _ =>
    mainTotal (tests (0 : Quad 1) 0) (latticeWeights (0 : Quad 1) k) P N -
      avg (below Set.univ N) (occupied k 0 P N)

private theorem distribute {ι : Type} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hs : (s.card : ℝ) ≠ 0) :
    avg s (fun x => f x + (y - avg s f)) = y := by
  rw [avg, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hs]
  change avg s f + (y - avg s f) = y
  ring

private theorem main_eq (k : ℕ → ℕ) (P : ℕ) :
    ∀ᶠ N in atTop, (packet k).main P N =
      mainTotal (tests (0 : Quad 1) 0) (latticeWeights (0 : Quad 1) k) P N := by
  filter_upwards [Frequency.tendsto_denominator.eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 12))] with N hN
  exact distribute (below Set.univ N) (occupied k 0 P N) _ (fun h => hN.ne' (by simp [h]))

private theorem replace_main {f g : ℕ → ℝ} {A : ℝ}
    (hf : FixedCounts f A) (hg : ∀ᶠ n in atTop, g n = f n) :
    FixedCounts g A := by
  obtain ⟨Ω,t,m,D,μ,ν,w,hμ,hν,hc,hw,hb,ha,he,ht⟩ := hf
  refine ⟨Ω,t,m,D,μ,ν,w,hμ,hν,hc,hw,hb,ha,?_,ht⟩
  filter_upwards [hg,he] with n h1 h2 using h1.trans h2

theorem upper_inputs : Nonempty (UpperBound.Inputs IntegralOrbit RationalOrbit) := by
  obtain ⟨k,hk,_,h⟩ := unrestricted_counts
  refine ⟨⟨packet k, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 17] with P hP
  refine ⟨replace_main (h P (by omega)) (main_eq k P), missingRaw_limit k hk 0 P, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  intro x hx
  exact ⟨fun o _ => missing_mem k N o, sub_nonneg.mpr (occupied_le_main k P hN),
    upper_label hP hx⟩

theorem unconditional_upper :
    Upper (fun N => avg (below Set.univ N) (fun x => Selmer.order x)) 12 :=
  UpperBound.upper upper_inputs.some

#print axioms unconditional_upper

end TwoMarked.Mask
