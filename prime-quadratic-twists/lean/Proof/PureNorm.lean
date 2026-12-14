import PrimeTwists.GramData
import PrimeTwists.OrderLatticeBasic

/-!
# The rational norm of a rank-three trace-zero order lattice

Clear the denominator in one orthogonalization step. The resulting two
pure elements anticommute, and their product is again a lattice vector.
Its shell index is the product of the first two indices. Projection onto
this orthogonal triple gives rational coordinates on the entire lattice.
-/

noncomputable section
namespace PrimeTwists.Canonical

open LatticeTheta Module ZLattice
open scoped RealInnerProductSpace

namespace PureNorm

variable (A : OrderLattice)

abbrev pairing := A.hN.isIntegral.integralForm

theorem positive (x : A.N) (hx : x ≠ 0) : 0 < shellIndex x := by
  have hne : (x : A.V) ≠ 0 := fun h => hx (Subtype.ext h)
  have hs := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  rw [norm_sq_shellIndex A.hN] at hs
  exact_mod_cast (by linarith : 0 < (shellIndex x : ℝ))

theorem diagonal (x : A.N) : pairing A x x = 2 * shellIndex x := by
  apply Int.cast_injective (α := ℝ)
  rw [pairing, IsIntegral.integralForm_cast, real_inner_self_eq_norm_sq,
    norm_sq_shellIndex A.hN]
  push_cast
  rfl

/-- Polarization of the order's square identity. -/
theorem anti_iff (x y : A.N) :
    A.ι x * A.ι y + A.ι y * A.ι x = 0 ↔ pairing A x y = 0 := by
  have eq : A.ι x * A.ι y + A.ι y * A.ι x = -(pairing A x y : A.R) := by
    calc
      _ = A.ι (x + y) ^ 2 - A.ι x ^ 2 - A.ι y ^ 2 := by rw [map_add]; noncomm_ring
      _ = _ := by
        rw [A.square, A.square, A.square, pairing, GramData.polar A.hN]
        push_cast
        abel
  rw [eq, neg_eq_zero, Int.cast_eq_zero]

/-- The scalar-mod-two condition is multiplicatively closed. -/
theorem mul_half (x y : A.N) :
    ∃ (a : ℤ) (z : A.R), A.ι x * A.ι y = a • (1 : A.R) + (2 : ℕ) • z := by
  obtain ⟨a,u,hu⟩ := A.half x
  obtain ⟨b,v,hv⟩ := A.half y
  refine ⟨a * b, u * A.ι y + (a : A.R) * v, ?_⟩
  rw [hu, hv]
  simp only [zsmul_eq_mul, mul_one, two_nsmul, Int.cast_mul]
  noncomm_ring

/-- The product of orthogonal pure elements supplies the third direction,
with the required normalization even at the prime two. -/
theorem product (x y : A.N) (hx : 0 < shellIndex x) (hy : 0 < shellIndex y)
    (hxy : pairing A x y = 0) :
    ∃ z : A.N, shellIndex z = shellIndex x * shellIndex y ∧
      pairing A x z = 0 ∧ pairing A y z = 0 := by
  have ha := (anti_iff A x y).mpr hxy
  have hsq : (A.ι x * A.ι y) ^ 2 = -((shellIndex x * shellIndex y : ℕ) : A.R) := by
    calc
      _ = A.ι x * (A.ι y * A.ι x) * A.ι y := by simp only [sq, mul_assoc]
      _ = -(A.ι x ^ 2 * A.ι y ^ 2) := by
        rw [eq_neg_of_add_eq_zero_right ha]
        noncomm_ring
      _ = _ := by rw [A.square, A.square, neg_mul_neg, Nat.cast_mul]
  obtain ⟨z,hz⟩ := A.realize_half (Nat.mul_pos hx hy) _ hsq (mul_half A x y)
  refine ⟨z.val, A.shell_index z, ?_, ?_⟩
  · rw [← anti_iff, hz, mul_assoc (A.ι x) (A.ι y), ← mul_add, ha, mul_zero]
  · rw [← anti_iff, hz, ← mul_assoc (A.ι y), ← add_mul, add_comm, ha, zero_mul]

/-- Orthogonalize the second basis vector without leaving the lattice. -/
theorem first_pair (b : Basis (Fin 3) ℤ A.N) :
    ∃ x y : A.N, 0 < shellIndex x ∧ 0 < shellIndex y ∧ pairing A x y = 0 := by
  let x := b 0
  let y := pairing A x x • b 1 - pairing A x (b 1) • x
  have hx := positive A x (b.ne_zero 0)
  have hy : y ≠ 0 := by
    intro h
    have he := congrArg (fun v : A.N => b.repr v 1) h
    have hn : pairing A x x ≠ 0 := by rw [diagonal]; omega
    apply hn
    simpa [x, y, Finsupp.single_apply] using he
  refine ⟨x, y, hx, positive A y hy, ?_⟩
  unfold y
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- The coefficient in the direction of a nonzero lattice vector. -/
def coord (x : A.N) : A.N →+ ℚ where
  toFun v := (pairing A x v : ℚ) / (2 * shellIndex x)
  map_zero' := by simp
  map_add' u v := by rw [map_add, Int.cast_add, add_div]

theorem coord_cast (x v : A.N) : (coord A x v : ℝ) =
    ⟪(x : A.V), (v : A.V)⟫ / (2 * shellIndex x) := by
  change (((pairing A x v / (2 * shellIndex x)) : ℚ) : ℝ) = _
  push_cast
  rw [pairing, IsIntegral.integralForm_cast]

/-- Synthesis in the three real directions. -/
def synth (x y z : A.N) : (Fin 3 → ℝ) →ₗ[ℝ] A.V where
  toFun t := t 0 • (x : A.V) + t 1 • (y : A.V) + t 2 • (z : A.V)
  map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' a t := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_smul, smul_add]

theorem inner_zero (x y : A.N) (h : pairing A x y = 0) :
    ⟪(x : A.V), (y : A.V)⟫ = 0 := by
  unfold pairing at h
  rw [← IsIntegral.integralForm_cast A.hN.isIntegral x y, h, Int.cast_zero]

theorem coefficients (x y z : A.N) (hx : 0 < shellIndex x) (hy : 0 < shellIndex y)
    (hz : 0 < shellIndex z) (hxy : pairing A x y = 0) (hxz : pairing A x z = 0)
    (hyz : pairing A y z = 0) (t : Fin 3 → ℝ) :
    ⟪(x : A.V), synth A x y z t⟫ / (2 * shellIndex x) = t 0 ∧
    ⟪(y : A.V), synth A x y z t⟫ / (2 * shellIndex y) = t 1 ∧
    ⟪(z : A.V), synth A x y z t⟫ / (2 * shellIndex z) = t 2 := by
  have hi := inner_zero A x y hxy
  have hj := inner_zero A x z hxz
  have hk := inner_zero A y z hyz
  simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sq_shellIndex A.hN, hi, hj, hk,
    (real_inner_comm _ _).trans hi, (real_inner_comm _ _).trans hj, (real_inner_comm _ _).trans hk,
    mul_zero, add_zero, zero_add]
  exact ⟨mul_div_cancel_right₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_right₀ _ (by positivity)⟩

theorem onto (b : Basis (Fin 3) ℤ A.N) (x y z : A.N) (hx : 0 < shellIndex x)
    (hy : 0 < shellIndex y) (hz : 0 < shellIndex z) (hxy : pairing A x y = 0)
    (hxz : pairing A x z = 0) (hyz : pairing A y z = 0) :
    Function.Surjective (synth A x y z) := by
  have hdim : finrank ℝ (Fin 3 → ℝ) = finrank ℝ A.V := by
    rw [finrank_fintype_fun_eq_card, ← ZLattice.rank ℝ A.N, finrank_eq_card_basis b]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  intro u v huv
  have hu := coefficients A x y z hx hy hz hxy hxz hyz u
  have hv := coefficients A x y z hx hy hz hxy hxz hyz v
  rw [huv] at hu
  funext i
  fin_cases i
  · exact hu.1.symm.trans hv.1
  · exact hu.2.1.symm.trans hv.2.1
  · exact hu.2.2.symm.trans hv.2.2

theorem expansion (b : Basis (Fin 3) ℤ A.N) (x y z : A.N) (hx : 0 < shellIndex x)
    (hy : 0 < shellIndex y) (hz : 0 < shellIndex z) (hxy : pairing A x y = 0)
    (hxz : pairing A x z = 0) (hyz : pairing A y z = 0) (v : A.N) :
    (shellIndex v : ℚ) = shellIndex x * coord A x v ^ 2 + shellIndex y * coord A y v ^ 2 +
      shellIndex z * coord A z v ^ 2 := by
  obtain ⟨t,ht⟩ := onto A b x y z hx hy hz hxy hxz hyz v
  obtain ⟨hx',hy',hz'⟩ := coefficients A x y z hx hy hz hxy hxz hyz t
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [coord_cast, coord_cast, coord_cast, ← ht, hx', hy', hz']
  have hn := norm_sq_shellIndex A.hN v
  rw [← real_inner_self_eq_norm_sq, ← ht] at hn
  have hi := inner_zero A x y hxy
  have hj := inner_zero A x z hxz
  have hk := inner_zero A y z hyz
  simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_shellIndex A.hN,
    hi, hj, hk, (real_inner_comm _ _).trans hi, (real_inner_comm _ _).trans hj,
    (real_inner_comm _ _).trans hk] at hn
  linarith only [hn]

end PureNorm

open PureNorm

/-- The pure quaternion norm decomposition follows from the order axioms
and the rank-three hypothesis. The lattice need not have an orthogonal
integral basis. -/
theorem rational_norm (A : OrderLattice) (b : Basis (Fin 3) ℤ A.N) :
    ∃ (a b : ℚ) (f : A.N →+ (Fin 3 → ℚ)), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ v, (shellIndex v : ℚ) = a * f v 0 ^ 2 + b * f v 1 ^ 2 + a * b * f v 2 ^ 2 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := first_pair A b
  obtain ⟨z, hz, hxz, hyz⟩ := product A x y hx hy hxy
  let f : A.N →+ (Fin 3 → ℚ) := {
    toFun v := fun i => coord A (![x, y, z] i) v
    map_zero' := by funext i; exact map_zero _
    map_add' u v := by funext i; exact map_add _ u v }
  refine ⟨shellIndex x, shellIndex y, f, by positivity, by positivity, fun v => ?_⟩
  have he := expansion A b x y z hx hy (by rw [hz]; positivity) hxy hxz hyz v
  rw [hz, Nat.cast_mul] at he
  exact he

#print axioms rational_norm

end PrimeTwists.Canonical
