import RealCountRows
import RealCountTri
import OrbitRoots

/-! # Finite integral orbit sets via explicit reduction -/
open Finset Matrix
noncomputable section
namespace TwoMarked.RealCount
open QuarticGap Orbit

lemma no_first_root {B : Mat ℤ}
    (hi : Orbit.Irreducible ((algebraMap ℤ ℚ).mapMatrix B)) (g : G' ℤ) :
    NoFirstRoot (g • B) := by
  intro i he
  apply hi i
  apply HasRoot.pull (g := project (G'.map (algebraMap ℤ ℚ) g))
  rw [project_smul,← G'.map_smul]
  refine ⟨![1,0],?_,?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · rw [← map_quarticOf]
    simp [eval,Q.map,he]

lemma width_top {C : ℝ} (hc : 0 < C) (j : Shape) (s : Index) :
    width C j s ≤ C * D j := by
  apply (width_mono hc.le j (subset_univ s)).trans_eq
  have hd := D_pos j
  rw [width,weightFactor,prod_pow,← D,Nat.cast_pow]
  field_simp

lemma shape_max {B : Mat ℤ} {C : ℝ} (hc : 0 < C) {j : Shape} (hn : NoFirstRoot B)
    (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s) :
    ∀ i, (2:ℝ)^j i ≤ C := by
  by_cases h : coef B ∅ = 0
  · exact shape_bound hn h hc hb
  have hD : 1 ≤ width C j ∅ := le_trans (by exact_mod_cast Int.one_le_abs h) (hb _)
  rw [width_empty,le_div_iff₀ (D_pos _),one_mul] at hD
  intro i
  refine le_trans ?_ hD
  have hm : 2^j i ≤ D j := single_le_prod (f := fun i => (2:ℕ)^j i) (fun _ _ => Nat.one_le_iff_ne_zero.mpr
    (by positivity)) (mem_univ i)
  exact_mod_cast hm

lemma in_box {B : Mat ℤ} {C : ℝ} (hc : 0 < C) {j : Shape}
    (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s)
    (r c : Fin 4) : |(B r c : ℝ)| ≤ C * D j := by
  have h := (hb (subsetOf r c)).trans (width_top hc _ _)
  simpa only [coef,pos_subsetOf] using h

lemma D_top {C : ℝ} {j : Shape} (hm : ∀ i, (2:ℝ)^j i ≤ C) :
    (D j : ℝ) ≤ C^4 := by
  rw [D,Nat.cast_prod]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ∏ _ : Fin 4, C := by
      gcongr ∏ i, ?_ with i
      exact hm i
    _ = C^4 := by simp

theorem reduce_irreducible {B : Mat ℤ} {R : ℝ} (hR : 1 ≤ R)
    (hb : HasBoundedRep B R) (hi : Orbit.Irreducible ((algebraMap ℤ ℚ).mapMatrix B)) :
    ∃ g : G' ℤ, ∃ j : Shape,
      (∀ s, |(↑(coef (g • B) s) : ℝ)| ≤ width (1296*R) j s) ∧ NoFirstRoot (g • B) ∧
      (∀ i, (2:ℝ)^j i ≤ 1296*R) ∧ (∀ r c, |(↑((g • B) r c) : ℝ)| ≤ (1296*R)^5) := by
  obtain ⟨g,j,hg⟩ := hb.reduce
  have hc : 0 < 1296*R := by linarith
  have hn := no_first_root hi g
  have hm := shape_max hc hn hg
  refine ⟨g,j,hg,hn,hm,fun r c => (in_box hc hg r c).trans ?_⟩
  rw [show 5 = 4 + 1 from rfl,pow_succ']
  exact mul_le_mul_of_nonneg_left (D_top hm) hc.le

lemma finite_integral_box (C : ℝ) :
    {B : Mat ℤ | ∀ i j, |(B i j : ℝ)| ≤ C}.Finite := by
  have hs := Set.Finite.pi (fun _ : Fin 4 => Set.Finite.pi (fun _ : Fin 4 =>
    Set.finite_Icc ⌈-C⌉ ⌊C⌋))
  refine (hs.preimage Matrix.of.symm.injective.injOn).subset ?_
  intro B hB i _ j _
  exact ⟨Int.ceil_le.mpr (abs_le.mp (hB i j)).1, Int.le_floor.mpr (abs_le.mp (hB i j)).2⟩

theorem finite_orbits {P : Mat ℤ → Prop} {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ B, P B → HasBoundedRep B R ∧ Orbit.Irreducible ((algebraMap ℤ ℚ).mapMatrix B)) :
    (Quotient.mk (MulAction.orbitRel (G ℤ) (Mat ℤ)) '' {B | P B}).Finite := by
  let π := Quotient.mk (MulAction.orbitRel (G ℤ) (Mat ℤ))
  apply ((finite_integral_box ((1296*R)^5)).image π).subset
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨hb,hi⟩ := h B hB
  obtain ⟨g,_,_,_,_,hbox⟩ := reduce_irreducible hR hb hi
  exact ⟨g • B,hbox,Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨project g,rfl⟩))⟩

end TwoMarked.RealCount

