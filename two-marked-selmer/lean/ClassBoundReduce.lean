import ClassBoundMetricDet
import ClassBoundGram

/-! # A reduced basis with bounded product for the weighted embedding metric -/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound.Reduce

variable {K : Type*} [Field K] [NumberField K]

open scoped Real

variable {hK : finrank ℚ K = 3} {L : Set K} {m : ℚ} {v : Fin 3 → K} {δ : K}

lemma Q_add (δ x y : K) : Q δ (x+y) = Q δ x + Q δ y + 2*P δ x y := by
  rw [Q,P_add,P_add',P_add',symm δ y x,Q,Q]
  ring

lemma Q_neg (δ x : K) : Q δ (-x) = Q δ x := by
  rw [Q,P_neg,P_neg',neg_neg,Q]

private lemma off {x y : K} (hp : Q δ y ≤ Q δ (y+x)) (hn : Q δ y ≤ Q δ (y+(-x))) :
    |2*P δ x y| ≤ Q δ x := by
  rw [Q_add,symm δ y x] at hp
  rw [Q_add,Q_neg,P_neg',symm δ y x] at hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma relations (h : Smallest hK L m (Q δ) v) (hm : 0 < m)
    (hQ : ∀ x ∈ L, x ≠ 0 → 1 ≤ Q δ x)
    (hs : Monotone (Q δ ∘ v)) :
    Relations (Q δ (v 0)) (Q δ (v 1)) (Q δ (v 2)) (2*P δ (v 0) (v 1))
      (2*P δ (v 0) (v 2)) (2*P δ (v 1) (v 2)) := by
  have he := h.improve hm hQ
  have hf := (h.permute (Equiv.swap (1:Fin 3) 2)).improve hm hQ
  refine ⟨Q_nonneg _ _,hs (show (0:Fin 3) ≤ 1 by decide),hs (show (1:Fin 3) ≤ 2 by decide),
    off ?_ ?_,off ?_ ?_,off ?_ ?_,?_,?_,?_,?_⟩
  · simpa [Equiv.swap_apply_def] using hf 1 0
  · simpa [Equiv.swap_apply_def] using hf (-1) 0
  · simpa using he 1 0
  · simpa using he (-1) 0
  · simpa using he 0 1
  · simpa using he 0 (-1)
  · have hh := he 1 1
    simp only [one_smul,Q_add,P_add,symm δ (v 2) (v 0),symm δ (v 2) (v 1)] at hh
    linarith only [hh]
  · have hh := he 1 (-1)
    simp only [one_smul,neg_smul,Q_add,Q_neg,P_add,P_neg',symm δ (v 2) (v 0),
      symm δ (v 2) (v 1)] at hh
    linarith only [hh]
  · have hh := he (-1) 1
    simp only [one_smul,neg_smul,Q_add,Q_neg,P_add,P_neg',P_neg,symm δ (v 2) (v 0),
      symm δ (v 2) (v 1)] at hh
    linarith only [hh]
  · have hh := he (-1) (-1)
    simp only [one_smul,neg_smul,Q_add,Q_neg,P_add,P_neg',P_neg,symm δ (v 2) (v 0),
      symm δ (v 2) (v 1)] at hh
    linarith only [hh]

lemma det_formula (δ : K) (v : Fin 3 → K) :
    (G δ v).det = Q δ (v 0)*Q δ (v 1)*Q δ (v 2) +
      ((2*P δ (v 0) (v 1)) * (2*P δ (v 0) (v 2)) * (2*P δ (v 1) (v 2)) -
        Q δ (v 0) * (2*P δ (v 1) (v 2))^2 - Q δ (v 1) * (2*P δ (v 0) (v 2))^2 -
        Q δ (v 2) * (2*P δ (v 0) (v 1))^2) / 4 := by
  simp only [Matrix.det_fin_three,G,Matrix.of_apply,Q,symm δ (v 2) (v 0),symm δ (v 2) (v 1),
    symm δ (v 1) (v 0)]
  ring


def side (δ : K) (v : Fin 3 → K) := fun i => √(Q δ (v i))

private lemma lengths (h : Smallest hK L m (Q δ) v) (hm : 0 < m)
    (hd : |Algebra.norm ℚ δ| = m^2)
    (hQ : ∀ x ∈ L, x ≠ 0 → 1 ≤ Q δ x)
    (hs : Monotone (Q δ ∘ v)) :
    let s := side δ v
    √(D K) ≤ 2 * (s 0*s 1*s 2) ∧ s 0*s 1*s 2 ≤ 4 * √(D K) := by
  let A := Q δ (v 0)
  let B := Q δ (v 1)
  let C := Q δ (v 2)
  have hr := relations h hm hQ hs
  have hg := gram_det h.toCandidate hm δ hd
  have hl : A*B*C ≤ 12*D K := by
    rw [← hg,det_formula]
    exact product_bound hr
  have hu : D K ≤ 2*A*B*C := by
    rw [← hg,det_formula]
    exact det_bound hr
  have hA : 0 ≤ A := Q_nonneg _ _
  have hB : 0 ≤ B := Q_nonneg _ _
  have hC : 0 ≤ C := Q_nonneg _ _
  have hD := zero_le_one.trans (one_le_D K)
  change √(D K) ≤ 2 * (√A * √B * √C) ∧ √A * √B * √C ≤ 4 * √(D K)
  rw [← Real.sqrt_mul hA,← Real.sqrt_mul (mul_nonneg hA hB)]
  constructor
  · apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [hu,hD]⟩
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt hD]
  exact ⟨by positivity,by linarith only [hl,hD]⟩

lemma reduced (hm : 0 < m) (hδ : δ ≠ 0) (hd : |Algebra.norm ℚ δ| = m^2)
    (init : ∃ v, Candidate hK L m v)
    (hi : ∀ x ∈ L, IsIntegral ℤ x) (hdiv : ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (x*y/δ)) :
    ∃ b : Basis (Fin 3) ℚ K, (Submodule.span ℤ (Set.range b) : Set K) = L ∧
      let s := side δ b
      (∀ i, 1 ≤ s i) ∧ Monotone s ∧
      √(D K) ≤ 2 * (s 0*s 1*s 2) ∧ s 0*s 1*s 2 ≤ 4 * √(D K) := by
  have hQ (x) (hx : x ∈ L) (hn : x ≠ 0) := one_le_Q hδ hn (hdiv x hx x hx)
  obtain ⟨v,h,hs⟩ := smallest hm init hQ (compact hδ L hi)
  obtain ⟨b,hb⟩ := h.toCandidate.basis hm
  refine ⟨b,?_⟩
  rw [hb]
  refine ⟨h.spans,fun i => ?_,fun i j hij => Real.sqrt_le_sqrt (hs hij), lengths h hm hd hQ hs⟩
  exact Real.one_le_sqrt.mpr (hQ _ (h.toCandidate.mem i) (h.toCandidate.ne hm i))

end TwoMarked.ClassBound.Reduce

#print axioms TwoMarked.ClassBound.Reduce.reduced
