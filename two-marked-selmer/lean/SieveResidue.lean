import SieveResidueFinite
import SieveRemainderBase

/-! # Uniform local cost for each short prime

A square modulus gives density O(1/p²) and discrepancy O(p²/N^(1/24)).
The explicit bound holds for all masks at once. Only the lower bound on
the number of labels depends on the fixed modulus of the cylinder.
-/
noncomputable section
open Filter Topology
namespace TwoMarked.Mask
open Comparison Exhaust

variable {q P p N : ℕ} {F : Finset Label} {K : ℝ}

private theorem density {a c : ℕ} (ha : a ≤ c*p^30) (hp : p.Prime) :
    (a:ℝ) / ((p^2:ℕ):ℝ)^16 ≤ c * (1 / (p:ℝ)^2) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)

private theorem boundary (hk : 1 ≤ K) (hn : 0 < N) (p : ℕ) :
    ((p^2:ℕ):ℝ) / (16 * orbitScale K N) ≤ (p:ℝ)^2 / (N:ℝ)^(1/24:ℝ) := by
  rw [Nat.cast_pow,orbitScale,← mul_assoc]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact (le_max_right _ _).trans
    (le_mul_of_one_le_left (by positivity) (by linarith only [hk]))

private theorem density_boundary {a c : ℕ} (ha : a ≤ c*p^30) (hp : p.Prime)
    (hk : 1 ≤ K) (hn : 0 < N) :
    (a:ℝ) / ((p^2:ℕ):ℝ)^16 + ((p^2:ℕ):ℝ) / (16 * orbitScale K N) ≤
      ((c:ℝ)+1) * costBound N p := by
  refine (add_le_add (density ha hp) (boundary hk hn p)).trans ?_
  rw [costBound, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

private theorem volume (K : ℝ) (hn : 0 < N) :
    (16 * orbitScale K N)^16 = (16*K)^16 * (N:ℝ)^(2/3:ℝ) := by
  have hone : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [orbitScale,max_eq_right (Real.one_le_rpow hone (by norm_num)),← mul_assoc,
    mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The count before dividing by the number of labels. -/
theorem selected_bound (hk : 1 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {q P N : ℕ} {F : Finset Label},
      0 < N → ∀ (s : Shapes q P F (orbitScale K N)) (p : ℕ), p.Prime →
        ((selected q P F s.B p).card:ℝ) ≤ L * costBound N p * (N:ℝ)^(2/3:ℝ) := by
  obtain ⟨c,hc⟩ := localRows_bound
  refine ⟨((c:ℝ)+1) * (3^16 * (16*K)^16) * 16, by positivity, ?_⟩
  intro q P N F hn s p hp
  let _ : Fact p.Prime := ⟨hp⟩
  refine (s.selected_upper p).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (density_boundary (hc p) hp hk hn) (by positivity)) (by positivity)).trans ?_
  rw [volume K hn]
  exact le_of_eq (by ring)

/-- The fixed-modulus density is positive, so the estimate remains uniform
after normalizing by the cylinder size. -/
theorem residue_bound {m : ℕ} [NeZero m] (u : Coverage.Quad m) {q : ℕ}
    {P : ℕ → ℕ} {K : ℝ} (A : ∀ k N, Shapes q (P k) (unitFamily u N) (orbitScale K N))
    (hk : 1 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N in atTop, ∀ k p : ℕ, p.Prime →
      residueMean (unitFamily u) (windows q P) (fun i n => mainBody (A i n).B) k N p ≤
        L * costBound N p := by
  obtain ⟨L,hl,h⟩ := selected_bound hk
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let d := 1 / (m:ℝ)^4 * 6
  have hd : 0 < d := by unfold d; positivity
  have hlt : d < 1 / (m:ℝ)^4 * 12 :=
    mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  refine ⟨L/d, by positivity, ?_⟩
  filter_upwards [(tendsto_order.mp (normalized_size u)).1 d hlt,
    eventually_gt_atTop 0] with N hs hn
  have hd' := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)^(2/3:ℝ))).mp hs
  have hcard := lt_trans (by positivity) hd'
  intro k p hp
  rw [residueMean_eq]
  refine (div_le_iff₀ hcard).mpr ((h hn (A k N) p hp).trans ?_)
  have hc : 0 ≤ costBound N p := by unfold costBound; positivity
  calc
    _ = L/d * costBound N p * (d * (N:ℝ)^(2/3:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd'.le (by positivity)

end TwoMarked.Mask

#print axioms TwoMarked.Mask.residue_bound
