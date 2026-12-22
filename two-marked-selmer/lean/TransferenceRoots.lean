import TransferencePencil

/-! # An integer sublevel estimate by comparison with complex roots -/

namespace TwoMarked.Pencil
open Polynomial Finset TwoMarked.Orbit
open scoped Classical

private theorem away (s : Multiset ℂ) (t : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ s, r ≤ ‖t-z‖) :
    r^s.card ≤ ‖(s.map fun z => t-z).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h z (by simp)) (ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)))
      (by positivity) (by positivity)

theorem near_root (P : ℂ[X]) (t : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ‖P.eval t‖ < ‖P.leadingCoeff‖ * r^P.natDegree) :
    ∃ z ∈ P.roots, ‖t-z‖ < r := by
  by_contra! hbad
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots, norm_mul, hs.natDegree_eq_card_roots] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (away _ _ hr hbad) (norm_nonneg _))

noncomputable def window (r : ℝ) (z : ℂ) := Icc ⌈z.re-r⌉ ⌊z.re+r⌋

theorem window_card (r : ℝ) (z : ℂ) : (window r z).card ≤ ⌊2*r+1⌋₊ := by
  rw [window, Int.card_Icc]
  by_cases e : 0 ≤ ⌊z.re+r⌋+1-⌈z.re-r⌉
  · apply Nat.le_floor
    rw [← Int.cast_natCast, Int.toNat_of_nonneg e, Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (z.re+r), Int.le_ceil (z.re-r)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge e)]
    exact Nat.zero_le _

noncomputable def candidate (W : Mat ℤ) (r : ℝ) : Finset ℤ :=
  (poly (toComplex V) (toComplex W)).roots.toFinset.biUnion (window r)

theorem candidate_card (W : Mat ℤ) (r : ℝ) : (candidate W r).card ≤ 24 * ⌊2*r+1⌋₊ := by
  let P := poly (toComplex V) (toComplex W)
  have hd : P.natDegree = 24 := (poly_degree _ _ (by rw [V_disc]; norm_num)).1
  refine card_biUnion_le.trans ((sum_le_sum (fun z _ => window_card r z)).trans ?_)
  rw [sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (Multiset.toFinset_card_le P.roots).trans
    ((IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hd).le


attribute [local irreducible] endpointDisc

private theorem at_degree {D : ℝ} {P : ℂ[X]} {n : ℤ} {r : ℝ}
    (h : D < r^24)
    (h₁ : ‖P.eval (n:ℂ)‖ = 256 * D)
    (h₂ : P.natDegree = 24) (h₃ : P.leadingCoeff = 16384) :
    ‖P.eval (n:ℂ)‖ < ‖P.leadingCoeff‖ * r^P.natDegree := by
  have hn : ‖(16384:ℂ)‖ = 16384 := by norm_num
  rw [h₁,h₂,h₃,hn]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 256))
    (mul_le_mul_of_nonneg_right (by norm_num : (256:ℝ) ≤ 16384) (by positivity))

theorem candidate_mem (W : Mat ℤ) (n : ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : |endpointDisc (n • V + W)| < r^24) :
    n ∈ candidate W r := by
  let P := poly (toComplex V) (toComplex W)
  have h₁ : ‖P.eval (n:ℂ)‖ = 256 * |endpointDisc (n • V + W)| := by
    have he : toComplex (n • V + W) = (n:ℂ) • toComplex V + toComplex W := by
      ext i j
      change ((n * V i j + W i j : ℤ) : ℂ) = (n : ℂ)*(V i j:ℂ)+(W i j:ℂ)
      push_cast
      rfl
    rw [← abs_disc, he, poly_eval]
  have hp := poly_degree (toComplex V) (toComplex W) (by rw [V_disc]; norm_num)
  have h₂ := at_degree (P := P) (n := n) h h₁ hp.1 (hp.2.trans V_disc)
  obtain ⟨z,hz,hw⟩ := near_root P n hr h₂
  refine mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz, mem_Icc.mpr ?_⟩
  have ht := (Complex.abs_re_le_norm _).trans hw.le
  rw [Complex.sub_re, Complex.intCast_re, abs_le] at ht
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

end TwoMarked.Pencil

