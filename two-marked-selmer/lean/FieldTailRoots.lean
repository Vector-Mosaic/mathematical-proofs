import FieldTailLabels
import UpperField
import ArithmeticCells
import DivisionHeight

/-!
# From the irreducibility witness to the trace-zero generators
-/

noncomputable section
open Finset NumberField Polynomial IntermediateField
open TwoMarked.UpperBound TwoMarked.Exhaust TwoMarked.Coverage
open scoped Classical
namespace TwoMarked.FieldTail

theorem carried_of_irreducible {x : Label} (hn : ¬ Reducible x) : ∃ k, carries x k := by
  obtain ⟨z,hz⟩ := exists_root x
  obtain ⟨u,he,hg⟩ := root_presentation (Division.presents x) hz
  let k : Cubic := ⟨ℚ⟮z⟯,root_degree hn hz⟩
  have e := (Division.eval_short x u).symm.trans he
  exact ⟨k,u,e,IntermediateField.adjoin_eq_top_iff.mp hg⟩

theorem integral_root {x : Label} {k : Cubic} (h : carries x k) :
    ∃ z : 𝓞 k.F, root x k (z:k.F) ∧ Algebra.trace ℤ (𝓞 k.F) z = 0 := by
  obtain ⟨u,hu⟩ := h
  have he := (Division.eval_short x u).trans hu.1
  have hi : IsIntegral ℤ u :=
    ⟨(Division.poly x).toPoly,_root_.Cubic.monic_of_a_eq_one rfl,he⟩
  let z : 𝓞 k.F := ⟨u,hi⟩
  refine ⟨z,hu,?_⟩
  have ht := short_trace k.F k.degree (Division.poly x) rfl rfl u he
    (IntermediateField.adjoin_eq_top_iff.mpr hu.2)
  change Algebra.trace ℚ k.F (z:k.F) = 0 at ht
  rw [← Algebra.coe_trace_int] at ht
  exact_mod_cast ht

/-- At the cutoff p^24>N^7 the short-equation discriminant divided
by p² is bounded by a constant times H^5. -/
abbrev discFactor : ℕ := 136048896 * 3747 * 2^12

theorem small_disc {N : ℕ} {x : Label} {k : Cubic} {p : ℕ}
    (hx : x ∈ below Set.univ N) (hn : 1 ≤ Nat.nthRoot 12 N) (hp : N^7 < p^24)
    (hd : p^2 * (NumberField.discr k.F).natAbs ≤ 136048896 * (model x).Δ.natAbs) :
    ClassBound.D k.F ≤ (discFactor : ℝ) * (Nat.nthRoot 12 N : ℝ)^5 := by
  let H := Nat.nthRoot 12 N
  have hH : 1 ≤ H := hn
  have lo : H^12 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hi : N ≤ (2*H)^12 := (Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N).le.trans
    (Nat.pow_le_pow_left (by change H+1 ≤ 2*H; omega) _)
  have hlow : H^7 ≤ p^2 := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [pow_right_comm,← pow_mul p]
    exact (Nat.pow_le_pow_left lo 7).trans hp.le
  obtain ⟨_,ht,he⟩ := mem_below.mp hx
  have hd' := delta_upper (mem_height.mpr ⟨ht.trans hi,he⟩)
  have h : (NumberField.discr k.F).natAbs ≤ discFactor * H^5 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < H) 7)
    calc
      _ ≤ _ := (Nat.mul_le_mul_right _ hlow).trans hd
      _ ≤ 136048896 * (3747 * (2*H)^12) := Nat.mul_le_mul_left _ hd'
      _ = _ := by unfold discFactor; ring
  unfold ClassBound.D
  exact_mod_cast h

end TwoMarked.FieldTail
