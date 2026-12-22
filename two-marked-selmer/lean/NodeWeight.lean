import ArithmeticCells
import DivisionNode
import UpperFieldRoot
import ClassBoundPoints
import FieldSelmerWeight
import Comparison

/-! # A uniform weight bound whenever a large nodal prime is available -/
noncomputable section
open Filter Topology NumberField IntermediateField
open TwoMarked.UpperBound TwoMarked.ClassBound TwoMarked.Moving TwoMarked.Exhaust
open scoped Classical
namespace TwoMarked.Division

private def factor : ℝ := ((136048896 * (3747 * 2^12) : ℕ) : ℝ)

set_option maxHeartbeats 300000 in
lemma discriminant_at_node {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3) {x : Label} {N p : ℕ}
    (hx : x ∈ below Set.univ N) (hN : 3^84 ≤ N)
    (hp : square N x p) (hc : ¬p ∣ (model x).c₄.natAbs)
    {u : K} (hu : Polynomial.aeval u (poly x).toPoly = 0) (hg : ℚ⟮u⟯ = ⊤) :
    D K ≤ factor * ((N:ℝ)/(p:ℝ)^2) := by
  obtain ⟨h₁,h₂,hd⟩ := hp
  have hp3 : 3 < p := lt_of_not_ge (fun h => (hN.trans_lt h₂).not_ge (Nat.pow_le_pow_left h _))
  have h := node_bound hK hu hg h₁ hp3 hc hd (mem_below.mp hx).2.2
  have hδ := Comparison.height_discr (show 1 ≤ N by omega)
    (mem_below.mp hx).2.1 (mem_below.mp hx).2.2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity),mul_comm (D _)]
  unfold D factor
  have ht := h.trans (Nat.mul_le_mul_left _ hδ)
  rw [← mul_assoc] at ht
  exact_mod_cast ht

set_option maxHeartbeats 900000 in
theorem weight_bound (h : Pointwise) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (u : Coverage.Quad m), Witnessed u →
      ∀ᶠ N : ℕ in atTop, ∀ x ∈ unitFamily u N, ∀ p : ℕ, square N x p →
      ¬p ∣ (model x).c₄.natAbs → weight x ≤
        K * (N:ℝ)^ε * ((N:ℝ)/(p:ℝ)^2)^(0.2785:ℝ) := by
  obtain ⟨A,hA,ha⟩ := FieldSelmer.label_weight hε
  obtain ⟨B,hB,hb⟩ := h
  have ht : 0 < factor := by unfold factor; positivity
  refine ⟨A*B*factor^(0.2785:ℝ),by positivity,fun m u hu => ?_⟩
  filter_upwards [eventually_ge_atTop (3^84)] with N hN
  intro x hx p hp hc
  have hf : x ∈ below Set.univ N := mem_below.mpr ⟨trivial,(mem_below.mp hx).2⟩
  have hn := Exhaust.irreducible hu hx
  obtain ⟨z,hz⟩ := exists_root x
  have hm := root_degree hn hz
  apply (ha N x hf hn _ hm _ (rootElement_spec hz)).trans
  have hw := hb _ hm
  obtain ⟨v,hv,hg⟩ := root_presentation (presents x) hz
  have hd := discriminant_at_node hm hf hN hp hc hv hg
  calc
    _ ≤ A * (N:ℝ)^ε * (B * (D ℚ⟮z⟯)^(0.2785:ℝ)) := by gcongr; exact hw
    _ ≤ A * (N:ℝ)^ε * (B * (factor * ((N:ℝ)/(p:ℝ)^2))^(0.2785:ℝ)) := by
      have hd0 := (one_le_D ℚ⟮z⟯).trans' zero_le_one
      gcongr
    _ = _ := by rw [Real.mul_rpow ht.le (by positivity)]; ring

end TwoMarked.Division

#print axioms TwoMarked.Division.weight_bound
