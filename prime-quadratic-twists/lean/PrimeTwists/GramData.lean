module

public import PrimeTwists.LatticeExpansion

@[expose] public section

/-!
# Gram determinants from trace-zero norm coordinates

For an even Euclidean lattice the integer grading of a shell is half the
squared norm. Polarizing that grading recovers the integral Gram form.
Rational quaternion coordinates and split trace-zero matrix coordinates
away from the prescribed primes then give the determinant statements
needed to combine the ternary theta series.

The coordinate maps are additive on the lattice itself. At a split prime
they are required to reach every residue triple. No determinant or
discriminant information is part of the data.
-/

noncomputable section
namespace PrimeTwists

open Module ZLattice LatticeTheta
open scoped Matrix

variable {V : Type*} [NormedAddCommGroup V]

/-- The rational norm is the pure quaternion norm. At p outside m the
split norm is the determinant of the matrix with rows (x,y), (z,-x). -/
structure GramData (N : Submodule ℤ V) (m : ℕ) where
  basis : Basis (Fin 3) ℤ N
  two : 2 ∣ m
  rational : ∃ (a b : ℚ) (f : N →+ (Fin 3 → ℚ)), a ≠ 0 ∧ b ≠ 0 ∧
    ∀ v, (shellIndex v : ℚ) = a * f v 0 ^ 2 + b * f v 1 ^ 2 + a * b * f v 2 ^ 2
  split : ∀ p : ℕ, p.Prime → ¬ p ∣ m →
    ∃ f : N →+ (Fin 3 → ZMod p), Function.Surjective f ∧
      ∀ v, (shellIndex v : ZMod p) = -(f v 0 ^ 2) - f v 1 * f v 2

namespace GramData

variable {N : Submodule ℤ V} {m : ℕ}

section Coordinates

variable {K : Type*} [CommRing K] (b : Basis (Fin 3) ℤ N) (f : N →+ (Fin 3 → K))

/-- Coordinate columns of the integral basis. -/
def columns : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => f (b j) i

theorem columns_mul (v : N) :
    columns b f *ᵥ (fun i => (b.repr v i : K)) = f v := by
  have h := congrArg f (b.sum_repr v)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  funext i
  have hi := congrFun h i
  rw [Finset.sum_apply] at hi
  simpa only [columns, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    zsmul_eq_mul, mul_comm] using hi

theorem columns_unit (hf : Function.Surjective f) : IsUnit (columns b f).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨v, rfl⟩ := hf y
  exact ⟨_, columns_mul b f v⟩

end Coordinates

variable [InnerProductSpace ℝ V]

/-- Polarization uses the same integer grading as the theta series. -/
theorem polar (hN : IsEven N) (x y : N) :
    hN.isIntegral.integralForm x y =
      (shellIndex (x + y) : ℤ) - shellIndex x - shellIndex y := by
  apply Int.cast_injective (α := ℝ)
  have h := norm_sq_shellIndex hN (x + y)
  rw [Submodule.coe_add, norm_add_sq_real, norm_sq_shellIndex hN, norm_sq_shellIndex hN] at h
  rw [IsIntegral.integralForm_cast]
  push_cast
  linarith only [h]

variable [DiscreteTopology N] [IsZLattice ℝ N]

/-- Compute the Gram determinant in any coefficient ring by pulling
back the polarized coordinate form. -/
theorem gram_pullback {K : Type*} [CommRing K] (hN : IsEven N)
    (b : Basis (Fin 3) ℤ N) (f : N →+ (Fin 3 → K)) (P : Matrix (Fin 3) (Fin 3) K)
    (hP : ∀ x y, (shellIndex (x + y) : K) - shellIndex x - shellIndex y =
      (f x) ⬝ᵥ (P *ᵥ f y)) :
    (gram N : K) = (columns b f).det ^ 2 * P.det := by
  have hmat : (Int.castRingHom K).mapMatrix
      (LinearMap.BilinForm.toMatrix b hN.isIntegral.integralForm) =
      (columns b f)ᵀ * (P * columns b f) := by
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
      polar hN]
    simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_natCast, hP]
    rfl
  have h := congrArg (Int.castRingHom K) (gram_eq_det hN b)
  rw [RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  simp only [Int.coe_castRingHom, Int.cast_natCast] at h
  rw [h]
  ring

/-- The diagonal pure norm yields a Gram determinant of twice a
rational square. In particular the factor of two cannot be discarded
when passing from the quadratic form to its Gram matrix. -/
theorem twice_square (h : GramData N m) (hN : IsEven N) :
    ∃ z : ℚ, (gram N : ℚ) = 2 * z ^ 2 := by
  obtain ⟨a, b, f, _, _, hf⟩ := h.rational
  let P : Matrix (Fin 3) (Fin 3) ℚ := !![2*a, 0, 0; 0, 2*b, 0; 0, 0, 2*a*b]
  refine ⟨2 * a * b * (columns h.basis f).det, ?_⟩
  rw [gram_pullback hN h.basis f P]
  · simp [P, Matrix.det_fin_three]
    ring
  · intro x y
    simp [hf, map_add, P, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring

theorem square_ratio {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {N' : Submodule ℤ V'} [DiscreteTopology N'] [IsZLattice ℝ N'] {m' : ℕ}
    (h : GramData N m) (h' : GramData N' m') (hN : IsEven N) (hN' : IsEven N') :
    IsSquare ((gram N : ℚ) / gram N') := by
  obtain ⟨x, hx⟩ := h.twice_square hN
  obtain ⟨y, hy⟩ := h'.twice_square hN'
  rw [hx, hy, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0), ← div_pow]
  exact (isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩

/-- Away from the specified primes the polar form of `-x² - yz`
has determinant two. Surjectivity of the split coordinates makes their
change of basis invertible. -/
theorem support (h : GramData N m) (hN : IsEven N) (p : ℕ) (hp : p.Prime)
    (hdiv : p ∣ gram N) : p ∣ m := by
  by_contra hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hsurj, hf⟩ := h.split p hp hn
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h' := mt (ZMod.natCast_eq_zero_iff 2 p).mp (fun hd => hn (hd.trans h.two))
    simpa only [Nat.cast_ofNat] using h'
  let P : Matrix (Fin 3) (Fin 3) (ZMod p) := !![-2, 0, 0; 0, 0, -1; 0, -1, 0]
  have hd : P.det = 2 := by
    simp [P, Matrix.det_fin_three]
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [gram_pullback hN h.basis f P, hd] at he
  · exact mul_ne_zero (pow_ne_zero _ (columns_unit h.basis f hsurj).ne_zero) htwo he
  · intro x y
    simp [hf, map_add, P, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring

/-- The same integral basis fixes the real rank of the full lattice. -/
theorem rank [FiniteDimensional ℝ V] (h : GramData N m) : finrank ℝ V = 3 := by
  rw [← ZLattice.rank ℝ N, finrank_eq_card_basis h.basis, Fintype.card_fin]

#print axioms gram_pullback
#print axioms twice_square
#print axioms square_ratio
#print axioms support
#print axioms rank

end GramData
end PrimeTwists
end
