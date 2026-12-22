import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite polynomial code bound

The energy (sum of squared entries) of a symmetric kernel is at least
its squared trace divided by rank. A second positive kernel bounds the
same energy from above. A low-degree polynomial in each row bounds the
rank, using only the number of possible monomials.
-/

noncomputable section
namespace TwoMarked.Packing
open Finset Matrix MvPolynomial Unitary

variable {n k : ℕ} {L c η : ℝ} {ι : Type*} [Fintype ι]

/-- All exponent vectors up to the given degree, counted by stars and bars. -/
private def powersUpTo (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (range (k+1)).biUnion fun j => (univ : Finset (Fin n)).finsuppAntidiag j

private lemma card_powersUpTo (n k : ℕ) :
    (powersUpTo n k).card ≤ (n+k).choose k := by
  unfold powersUpTo
  apply card_biUnion_le.trans
  simp only [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_succ_succ]
    exact Nat.add_le_add_right ih _

/-- An evaluation matrix factors through a space with one coordinate per monomial. -/
theorem polynomial_rank (x : ι → Fin n → ℝ) (P : ι → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ k)
    (F : Matrix ι ι ℝ) (hF : ∀ i j, F i j = MvPolynomial.eval (x j) (P i)) :
    F.rank ≤ (n+k).choose k := by
  let D := powersUpTo n k
  let A : Matrix ι D ℝ := Matrix.of fun i d => (P i).coeff d.val
  let B : Matrix D ι ℝ := Matrix.of fun d j => ∏ a ∈ d.val.support, x j a ^ d.val a
  have hfac : F = A * B := by
    ext i j
    rw [hF, MvPolynomial.eval_eq, Matrix.mul_apply]
    let f := fun d : Fin n →₀ ℕ => (P i).coeff d * ∏ a ∈ d.support, x j a ^ d a
    have hs : (P i).support ⊆ D := by
      intro d hd
      exact mem_biUnion.mpr ⟨d.sum fun _ e => e,
        mem_range.mpr (Nat.lt_succ_of_le ((le_totalDegree hd).trans (hdeg i))),
        mem_finsuppAntidiag'.mpr ⟨rfl, subset_univ _⟩⟩
    calc
      _ = ∑ d ∈ D, f d := by
        apply sum_subset hs
        intro d _ hd
        simp [notMem_support_iff.mp hd]
      _ = _ := (sum_attach D f).symm
  rw [hfac]
  apply (rank_mul_le_left _ _).trans
  apply A.rank_le_card_width.trans
  rw [Fintype.card_coe]
  exact card_powersUpTo n k

/-- The spectral theorem and Cauchy--Schwarz on just the nonzero eigenvalues. -/
theorem trace_rank (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  classical
  have hsq : (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
      conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
    simp [sq]
  rw [h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype, hsq]
  let S := univ.filter fun i => h.eigenvalues i ≠ 0
  have es : ∑ i ∈ S, h.eigenvalues i = ∑ i, h.eigenvalues i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hni
    simpa [hi] using hni
  have es2 : ∑ i ∈ S, h.eigenvalues i ^ 2 = ∑ i, h.eigenvalues i ^ 2 := by
    apply sum_subset (filter_subset _ _)
    intro i hi hni
    simp [show h.eigenvalues i = 0 by simpa [hi] using hni]
  simpa only [es, es2, RCLike.ofReal_real_eq_id, id_eq] using
    (sq_sum_le_card_mul_sum_sq (s := S) (f := h.eigenvalues))

/-- A product of positive semidefinite matrices has nonnegative trace. -/
theorem trace_pair_nonneg {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let U : Matrix ι ι ℝ := ha.isHermitian.eigenvectorUnitary
  rw [ha.isHermitian.spectral_theorem, conjStarAlgAut_apply, trace_mul_cycle,
    trace_mul_cycle, ← Matrix.mul_assoc]
  simp only [Matrix.trace, diag_apply, mul_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  exact sum_nonneg fun i _ => mul_nonneg
    ((hb.conjTranspose_mul_mul_same U).diag_nonneg (i := i)) (ha.eigenvalues_nonneg i)

/-- Bound the squared kernel energy. The diagonal contributes at most
one squared diagonal entry per point and off-diagonal terms contribute
nonpositively after adding back the energy with coefficient η. -/
theorem code_energy (x : ι → Fin n → ℝ) (F : Matrix ι ι ℝ) (hc : 0 < c)
    (hdiag : ∀ i, F i i = L) (hF : F.PosSemidef)
    (hG : Matrix.PosSemidef (Matrix.of fun i j =>
      ((∑ a, x i a * x j a) - (c+η)) * F i j))
    (hunit : ∀ i, (∑ a, x i a * x i a) = 1)
    (hcode : ∀ i j, i ≠ j → (∑ a, x i a * x j a) ≤ c) :
    η * (F * F).trace ≤ (Fintype.card ι : ℝ) * L^2 := by
  classical
  let G := Matrix.of fun i j => ((∑ a, x i a * x j a) - (c+η)) * F i j
  have hpos : 0 ≤ (G * F).trace := trace_pair_nonneg hG hF
  apply le_trans (le_add_of_nonneg_right hpos)
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, (if i = j then L^2 else 0) := by
      apply sum_le_sum
      intro j _
      have hsym : F j i = F i j := hF.isHermitian.apply i j
      rw [hsym]
      simp only [G, of_apply]
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, hdiag, hunit]
        nlinarith only [mul_nonneg hc.le (sq_nonneg L)]
      · rw [ite_eq_right h]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hcode i j h)) (sq_nonneg (F i j))]
    _ = _ := by simp

/-- The finite code bound. No condition on the dimension relative to
the degree, and no asymptotic assumption, enters here. -/
theorem code_bound (x : ι → Fin n → ℝ) (P : ι → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ k)
    (hdiag : ∀ i, MvPolynomial.eval (x i) (P i) = L)
    (hL : 0 < L) (hc : 0 < c) (_hc1 : c < 1) (hη : 0 < η)
    (F : Matrix ι ι ℝ) (hF : ∀ i j, F i j = MvPolynomial.eval (x j) (P i))
    (hpsd : F.PosSemidef)
    (hpsd' : Matrix.PosSemidef (Matrix.of fun i j =>
      ((∑ a, x i a * x j a) - (c+η)) * F i j))
    (hunit : ∀ i, (∑ a, x i a * x i a) = 1)
    (hcode : ∀ i j, i ≠ j → (∑ a, x i a * x j a) ≤ c) :
    η * Fintype.card ι ≤ ((n+k).choose k : ℝ) := by
  by_cases hzero : Fintype.card ι = 0
  · rw [hzero, Nat.cast_zero, mul_zero]; positivity
  have hcpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hdiag' : ∀ i, F i i = L := fun i => (hF i i).trans (hdiag i)
  have ht : F.trace = Fintype.card ι * L := by simp [Matrix.trace, hdiag']
  have he := code_energy x F hc hdiag' hpsd hpsd' hunit hcode
  apply le_trans _ (Nat.cast_le.mpr (polynomial_rank x P hdeg F hF))
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card ι : ℝ) * L^2 by positivity)
  calc
    _ = η * F.trace ^ 2 := by rw [ht]; ring
    _ ≤ η * ((F.rank : ℝ) * (F * F).trace) :=
      mul_le_mul_of_nonneg_left (trace_rank F hpsd.isHermitian) hη.le
    _ = F.rank * (η * (F * F).trace) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end TwoMarked.Packing

#print axioms TwoMarked.Packing.code_bound

