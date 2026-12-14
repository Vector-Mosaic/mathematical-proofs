import Mathlib

/-!
# Casting an integral Gram matrix to the reals

Clear denominators to get nonnegativity on rational vectors, then use
density. The determinant is strictly positive already over the integers,
so the real quadratic form has no null direction.
-/

namespace PrimeTwists.Canonical

variable {ι : Type*} [Fintype ι]

private theorem nonneg_rat (G : Matrix ι ι ℤ) (h : G.PosDef) (x : ι → ℚ) :
    0 ≤ dotProduct (fun i => (x i : ℝ))
      ((G.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (x i : ℝ))) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hden (i : ι) : ∃ z : ℤ, (z : ℚ) = ((d : ℤ) : ℚ) * x i := by
    obtain ⟨z, hz⟩ := hd i
    refine ⟨z, ?_⟩
    rw [← zsmul_eq_mul]
    exact hz
  choose y hy using hden
  let f := Int.castRingHom ℝ
  have hy' : f ∘ y = ((d : ℤ) : ℝ) • (fun i => (x i : ℝ)) := by
    funext i
    change (y i : ℝ) = ((d : ℤ) : ℝ) * (x i : ℝ)
    simpa using congrArg (Rat.cast : ℚ → ℝ) (hy i)
  have hpos : 0 ≤ dotProduct y (G.mulVec y) := by
    simpa using h.posSemidef.dotProduct_mulVec_nonneg y
  have hcast : 0 ≤ f (dotProduct y (G.mulVec y)) := by
    change 0 ≤ ((dotProduct y (G.mulVec y) : ℤ) : ℝ)
    exact_mod_cast hpos
  rw [f.map_dotProduct, show f ∘ G.mulVec y = (G.map f).mulVec (f ∘ y)
      from funext (f.map_mulVec G y), hy', Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at hcast
  have hn : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
  exact nonneg_of_mul_nonneg_right hcast (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))

/-- Positive definiteness of an integral matrix persists under real extension. -/
theorem real_posDef (G : Matrix ι ι ℤ) (h : G.PosDef) :
    (G.map (Int.cast : ℤ → ℝ)).PosDef := by
  classical
  let A := G.map (Int.cast : ℤ → ℝ)
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.isHermitian_iff_isSymm.mpr (h.isHermitian.isSymm.map _)
    intro v
    rw [star_trivial]
    have hd : DenseRange (Pi.map (fun _ : ι => (Rat.cast : ℚ → ℝ))) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact hd.induction_on (p := fun x => 0 ≤ dotProduct x (A.mulVec x)) v
      (isClosed_le continuous_const (by fun_prop)) (nonneg_rat G h)
  apply hA.posDef_iff_det_ne_zero.mpr
  change ((Int.castRingHom ℝ).mapMatrix G).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr h.det_pos.ne'

/-- The rank-three Gram matrix used for the trace-zero lattice. -/
theorem real_gram (G : Matrix (Fin 3) (Fin 3) ℤ) (hs : G.IsSymm)
    (hp : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (G.mulVec v)) :
    (G.map (Int.cast : ℤ → ℝ)).PosDef := by
  apply real_posDef
  exact Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
    fun v hv => by simpa using hp v hv

#print axioms real_posDef
#print axioms real_gram

end PrimeTwists.Canonical
