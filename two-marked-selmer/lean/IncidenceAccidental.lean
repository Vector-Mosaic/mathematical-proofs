import IncidenceAccidentalGeometry
import IncidenceLift
import IncidenceGeometricPrime

/-! # Accidental balanced reductions in the transference cube

The integral parameter contains a putative unique geometric flag.
Every balanced solution modulo a sufficiently large prime differs from
it. A bounded prime count follows from a single fixed polynomial system
with the prescribed parameters. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TwoMarked.Incidence
open Flags Transference Accidental

/-- For empty geometric singular locus the parameter can be the
constant line (1,0). In particular its height is identically one. -/
theorem Accidental.of_empty {r : ℝ} (hr : 1 ≤ r) {B : Tensor}
    (hn : ¬∃ y : Geometric.Frame (AlgebraicClosure ℚ), Geometric.Singular B y) :
    ∃ v : Inputs, (∀ i, v i ≠ 0) ∧ flagHeight v ≤ 120*(32*r)^5 ∧
      Geometric.Unique B (fun i j => (v i j : AlgebraicClosure ℚ)) := by
  refine ⟨fun _ => ![1,0],fun _ h => ?_,?_, fun y hy => (hn ⟨y,hy⟩).elim⟩
  · have he := congrFun h 0
    simp at he
  · have h : 1 ≤ (32*r)^5 := one_le_pow₀ (by linarith)
    simpa [flagHeight,lineNorm] using (show 1 ≤ 120*(32*r)^5 by linarith)

theorem accidental_bound :
    ∃ K : ℕ, ∀ᶠ T : ℝ in atTop,
      let r := T^((1:ℝ)/3 + 1/35976)
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ T ≤ (p:ℝ)) →
      ∀ B ∈ cube 16 ⌊r⌋₊, ∀ v : Inputs, (∀ i, v i ≠ 0) →
      flagHeight v ≤ 120*(32*r)^5 →
      Geometric.Unique B (fun i j => (v i j : AlgebraicClosure ℚ)) →
      (P.filter (fun p => ∃ x : Flag p, Balanced x ∧ B ∈ A x)).card ≤ K := by
  obtain ⟨K,hK⟩ := IncidenceLift.transfer system 2
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_small] with T ht hs
  intro r P hP B hb v hv hh hu
  have hheight := lt_of_le_of_lt hh hs
  apply hK T ht (parameters B v) (parameters_size B v ht hb hv hheight)
  · exact fun hx => (exists_solution_iff B v).mp hx hu
  intro p hp
  obtain ⟨hp,x,hx,ha⟩ := mem_filter.mp hp
  obtain ⟨hprime,hlarge⟩ := hP p hp
  let : Fact p.Prime := ⟨hprime⟩
  refine ⟨hprime,hlarge,(exists_solution_iff B v).mpr ?_⟩
  intro he
  exact different_of_small v hx hv (hheight.trans_le
    (Real.rpow_le_rpow (by linarith) hlarge (by norm_num)))
    (he _ (Geometric.singular_of_mem_A ha))

end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.accidental_bound
