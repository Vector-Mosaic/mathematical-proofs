import Mathlib

/-!
# Choosing integral shears

A nonzero polynomial with integer coefficients has an integral direction
whose first coordinate is one and in which its top homogeneous piece
is nonzero. Substitution along any parallel line gives that fixed
integer as the top coefficient, including over non-domain base rings.
-/

noncomputable section
open Finset
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {n : ℕ}

open MvPolynomial in
lemma top_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hp : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, ht⟩ := exists_mem_eq_sup P.support (support_nonempty.mpr hp)
    (fun d => d.sum fun _ r => r)
  apply support_nonempty.mp
  rw [support_homogeneousComponent]
  exact ⟨m, mem_filter.mpr ⟨hm, ht.symm⟩⟩

open MvPolynomial in
theorem chooseDirection {P : MvPolynomial (Fin (n+1)) ℤ} (hp : P ≠ 0) :
    ∃ v : Fin (n+1) → ℤ, v 0 = 1 ∧
      eval v (homogeneousComponent P.totalDegree P) ≠ 0 := by
  let H := homogeneousComponent P.totalDegree P
  by_contra! bad
  let t := fun i : Fin (n+1) => if i = 0 then (1 : MvPolynomial (Fin (n+1)) ℤ) else X i
  have hz : eval₂Hom C t H = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have he : (eval x).comp (eval₂Hom C t) = eval (fun i => if i = 0 then (1:ℤ) else x i) := by
      apply ringHom_ext
      · intro c
        rw [RingHom.comp_apply, eval₂Hom_C, eval_C, eval_C]
      intro i
      rw [RingHom.comp_apply, eval₂Hom_X', eval_X]
      by_cases hi : i = 0 <;> simp [t,hi]
    exact (DFunLike.congr_fun he H).trans (bad _ (by simp))
  let ϕ := Int.castRingHom ℚ
  let G := MvPolynomial.map ϕ H
  have hG : G ≠ 0 :=
    (map_ne_zero_iff _ (map_injective ϕ Int.cast_injective)).mpr (top_ne_zero hp)
  have hg : ∀ y : Fin (n+1) → ℚ, y 0 = 1 → eval y G = 0 := by
    intro y hy
    have he : (eval₂Hom ϕ y).comp (eval₂Hom C t) = eval₂Hom ϕ y := by
      apply ringHom_ext
      · intro c
        rw [RingHom.comp_apply, eval₂Hom_C]
      intro i
      rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
      by_cases hi : i = 0 <;> simp [t,hi,hy]
    unfold G
    rw [eval_map]
    change eval₂Hom ϕ y H = 0
    rw [← he, RingHom.comp_apply, hz, map_zero]
  apply hG
  apply funext_set (fun _ => {x : ℚ | x ≠ 0})
  · intro _
    exact (Set.finite_singleton (0:ℚ)).infinite_compl
  intro y hy
  have h₀ : y 0 ≠ 0 := hy 0 (Set.mem_univ _)
  have e := hg ((y 0)⁻¹ • y) (by simp [h₀])
  have hh : G.IsHomogeneous P.totalDegree := (homogeneousComponent_isHomogeneous _ _).map ϕ
  rw [hh.eval_smul] at e
  rw [map_zero]
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (inv_ne_zero h₀))

open Polynomial

variable {R : Type*} [CommRing R] {σ : Type*}

def affine (v : σ → ℤ) (w : σ → R) (j : σ) : R[X] :=
  C (v j : R) * X + C (w j)

private lemma prod_affine (v : σ → ℤ) (w : σ → R) (d : σ →₀ ℕ) (s : Finset σ) :
    (∏ i ∈ s, affine v w i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, affine v w i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (v i : R) ^ d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : (affine v w i).natDegree ≤ 1 := by
      unfold affine
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
    have hc : (affine v w i).coeff 1 = (v i : R) := by simp [affine]
    have hp : (affine v w i ^ d i).natDegree ≤ d i :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d i) hi')
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    have h := coeff_pow_of_natDegree_le (m:=d i) hi'
    rw [mul_one, hc] at h
    rw [h]

/-- Restrict P to the affine line w + v X. Its term of highest possible
    degree is the top homogeneous component of P evaluated at v. -/
theorem lineTop (v : σ → ℤ) (w : σ → R) (P : MvPolynomial σ ℤ) :
    let F := MvPolynomial.eval₂ (C.comp (Int.castRingHom R)) (affine v w) P
    F.natDegree ≤ P.totalDegree ∧ F.coeff P.totalDegree =
      (MvPolynomial.eval v (MvPolynomial.homogeneousComponent P.totalDegree P) : R) := by
  dsimp only
  rw [MvPolynomial.eval₂_eq]
  have hd : ∀ d ∈ P.support,
      ((C.comp (Int.castRingHom R)) (P.coeff d) * ∏ i ∈ d.support,
        affine v w i ^ d i).natDegree ≤ P.totalDegree := by
    intro d h
    exact (natDegree_C_mul_le _ _).trans
      ((prod_affine v w d d.support).1.trans (MvPolynomial.le_totalDegree h))
  refine ⟨natDegree_sum_le_of_forall_le _ _ hd, ?_⟩
  rw [finsetSum_coeff, MvPolynomial.eval_eq, MvPolynomial.support_homogeneousComponent,
      sum_filter, Int.cast_sum]
  apply sum_congr rfl
  intro d hd
  rw [RingHom.comp_apply, coeff_C_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases he : Finsupp.degree d = P.totalDegree
  · simp only [ite_eq_left he]
    rw [← he, Finsupp.degree_apply, (prod_affine v w d d.support).2]
    push_cast
    rfl
  have hlt : Finsupp.degree d < P.totalDegree := lt_of_le_of_ne (MvPolynomial.le_totalDegree hd) he
  rw [ite_eq_right he, Int.cast_zero, coeff_eq_zero_of_natDegree_lt
    ((prod_affine v w d d.support).1.trans_lt hlt), mul_zero]

end TwoMarked.GeometricSieve
