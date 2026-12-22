import PackingCap
import FieldTailRoots
import DivisionNode

/-! # The cost of a projected fibre at a nodal prime

H below is the integer twelfth root of the actual height cutoff. The chosen
prime only has to qualify for one label in the common short-equation fibre.
The bound counts all eligible labels with the given retained point and
partner index, including any whose separate qualifications differ. -/

noncomputable section
namespace TwoMarked.Packing

open Division ClassBound Finset UpperBound Exhaust FieldTail

theorem select_label {m : ℕ} {u : Coverage.Quad m} (hu : Witnessed u)
    {N : ℕ} {x : Label} (hx : x ∈ unitFamily u N) : ∃ i j, Selected x i j := by
  obtain ⟨p,q,_,_,hp,hq,_,_,_,h⟩ := Exhaust.tests hu
  exact witness_select hp hq (h N x hx).1 (h N x hx).2

private theorem node_size {N p : ℕ} {x : Label} (hx : x ∈ below Set.univ N)
    (hp : p.Prime) (h₃ : 3 < p) (hc : ¬ p ∣ (model x).c₄.natAbs)
    (hΔ : p^2 ∣ (model x).Δ.natAbs) {k : FieldTail.Cubic} (hk : carries x k) :
    D k.F ≤ (discFactor:ℝ) * ((Nat.nthRoot 12 N:ℝ)^12/(p:ℝ)^2) := by
  obtain ⟨z,hz,hg⟩ := hk
  have h := node_bound k.degree ((eval_short x z).trans hz)
    (IntermediateField.adjoin_eq_top_iff.mpr hg) hp h₃ hc hΔ (mem_below.mp hx).2.2
  have hm : p^2 * (NumberField.discr k.F).natAbs ≤ discFactor * (Nat.nthRoot 12 N)^12 := by
    apply h.trans
    apply (Nat.mul_le_mul_left _ (delta_upper (below_size hx))).trans_eq
    rw [mul_pow,←mul_assoc,←mul_assoc]
  have hp' := hp.pos
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (D _)]
  unfold D
  exact_mod_cast hm

/-- The prime and the label and index choices carry no implicit constants. -/
theorem selected_fibre_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N p : ℕ) (x : Label), x ∈ below Set.univ N →
      ¬ Reducible x → p.Prime → 3 < p → ¬ p ∣ (model x).c₄.natAbs →
      p^2 ∣ (model x).Δ.natAbs → ∀ (i : Fin 2) (j : Fin 3) (S : Finset Label),
      Fibre N x i j S →
      (S.card : ℝ) ≤ C * (Nat.nthRoot 12 N:ℝ)^ε *
        ((Nat.nthRoot 12 N:ℝ)^12/(p:ℝ)^2)^(0.0551:ℝ) := by
  obtain ⟨C,hC,h⟩ := cap_discriminant hε
  have hd : 0 < (discFactor:ℝ) := by unfold discFactor; positivity
  refine ⟨C * (discFactor:ℝ)^(0.0551:ℝ), by positivity, ?_⟩
  intro N p x hx hn hp h₃ hc hΔ i j S hS
  obtain ⟨k,hk⟩ := carried_of_irreducible hn
  have hD := node_size hx hp h₃ hc hΔ hk
  apply (h N x hx k.F k.degree hk i j S hS).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (zero_le_one.trans (one_le_D k.F)) hD (show 0 ≤ (0.0551:ℝ) by norm_num))
      (by positivity : 0 ≤ C * (Nat.nthRoot 12 N:ℝ)^ε)).trans_eq
  rw [Real.mul_rpow hd.le (by positivity)]
  rw [← mul_assoc, mul_right_comm C]

#print axioms select_label
#print axioms selected_fibre_bound

end TwoMarked.Packing
