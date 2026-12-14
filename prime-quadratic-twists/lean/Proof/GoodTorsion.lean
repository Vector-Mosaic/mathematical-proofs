import PrimeTwists.OrderTate

/-! The trace-zero lattice modulo an odd prime with full endomorphism action. -/

noncomputable section
namespace PrimeTwists.Canonical

open LatticeTheta Matrix

variable {A : OrderLattice} {r : ℕ} [Fact r.Prime]

theorem red_trace (T : OrderTate A r) (x : A.R) :
    (T.red x).trace = (A.tr x : ZMod r) := by
  change (PadicInt.toZMod.mapMatrix (T.rep x)).trace = _
  rw [trace_fin_two, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
    ← map_add, ← trace_fin_two, T.trace, map_intCast]

theorem trace_identity (T : OrderTate A r) : A.tr 1 = 2 := by
  apply Int.cast_injective (α := ℤ_[r])
  rw [← T.trace, map_one, Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_eq,
    Int.cast_ofNat, one_add_one_eq_two]

/-- Lift half the prescribed matrix, then remove its integral scalar trace. -/
theorem lift_traceless (T : OrderTate A r) (ho : r ≠ 2) (hs : Function.Surjective T.red)
    (M : Matrix (Fin 2) (Fin 2) (ZMod r)) (hm : M.trace = 0) :
    ∃ x : A.N, T.red (A.ι x) = M := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ho ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) Nat.prime_two).mp h)
  obtain ⟨y, hy⟩ := hs ((2 : ZMod r)⁻¹ • M)
  have htr : (A.tr y : ZMod r) = 0 := by
    rw [← red_trace T, hy, Matrix.trace_smul, hm, smul_zero]
  let z := (-A.tr y) • (1 : A.R) + (2 : ℕ) • y
  have hz : A.tr z = 0 := by
    unfold z
    rw [map_add, map_zsmul, map_nsmul, trace_identity T, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨x, hx⟩ := (A.range z).mpr ⟨hz, -A.tr y, y, rfl⟩
  refine ⟨x, ?_⟩
  rw [hx]
  unfold z
  rw [map_add, map_zsmul, map_one, map_nsmul, hy, ← Int.cast_smul_eq_zsmul (ZMod r),
    Int.cast_neg, htr, neg_zero, zero_smul, zero_add, ← Nat.cast_smul_eq_nsmul (ZMod r),
    Nat.cast_ofNat, smul_smul, mul_inv_cancel₀ h2, one_smul]

private def entries (r : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod r) →+ (Fin 3 → ZMod r) where
  toFun M := ![M 0 0, M 0 1, M 1 0]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' M N := by funext i; fin_cases i <;> rfl

/-- A full action on odd torsion gives the split determinant form on the lattice. -/
theorem split_norm (A : OrderLattice) (r : ℕ) [Fact r.Prime] (ho : r ≠ 2)
    (T : OrderTate A r) (hs : Function.Surjective T.red) :
    ∃ f : A.N →+ (Fin 3 → ZMod r), Function.Surjective f ∧
      ∀ v, (shellIndex v : ZMod r) = -(f v 0 ^ 2) - f v 1 * f v 2 := by
  refine ⟨(entries r).comp (T.red.toAddMonoidHom.comp A.ι), ?_, ?_⟩
  · intro v
    let M : Matrix (Fin 2) (Fin 2) (ZMod r) := !![v 0, v 1; v 2, -v 0]
    have hm : M.trace = 0 := by simp [M, Matrix.trace_fin_two]
    obtain ⟨x, hx⟩ := lift_traceless T ho hs M hm
    refine ⟨x, ?_⟩
    change entries r (T.red (A.ι x)) = v
    rw [hx]
    funext i
    fin_cases i <;> rfl
  · intro v
    let M := T.red (A.ι v)
    have ht : M 0 0 + M 1 1 = 0 := by
      dsimp only [M]
      rw [← Matrix.trace_fin_two, red_trace T, A.trace_zero, Int.cast_zero]
    have hd : M.det = (shellIndex v : ZMod r) := by
      dsimp only [M]
      rw [T.red_det, A.degree, Int.cast_natCast]
    change (shellIndex v : ZMod r) = -(M 0 0 ^ 2) - M 0 1 * M 1 0
    rw [← hd, Matrix.det_fin_two, eq_neg_of_add_eq_zero_right ht]
    ring

#print axioms split_norm

end PrimeTwists.Canonical
