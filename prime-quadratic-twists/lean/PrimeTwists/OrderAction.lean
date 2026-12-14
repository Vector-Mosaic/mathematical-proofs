module

public import PrimeTwists.OrderLattice

@[expose] public section

/-!
# Conjugation on trace-lattice shells

A unit preserves a prescribed negative square and the condition of being scalar
modulo two. These properties recover an actual point of each positive shell.
The zero shell is fixed. Negation commutes with this action and hence acts on
geometric orbits, even when the choice of orbit representatives is arbitrary.
-/

noncomputable section
namespace PrimeTwists.OrderLattice

open LatticeTheta

def conjugate {R : Type*} [Ring R] (g : Rˣ) : R →+* R where
  toFun x := (g : R) * x * ↑g⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]

variable (A : OrderLattice) {n : ℕ}

/-- The lattice vectors of half squared norm `n`. -/
abbrev Shell (n : ℕ) := ↥(shellIndices A.hN n)

theorem shell_square (x : A.Shell n) : A.ι x.val ^ 2 = -(n : A.R) := by
  rw [A.square, A.shell_index x]

theorem zero_shell (x : A.Shell 0) : A.ι x.val = 0 := by
  simpa using A.shell_square x

theorem exists_conjugate (g : A.Rˣ) (x : A.Shell n) :
    ∃ y : A.Shell n, A.ι y.val = conjugate g (A.ι x.val) := by
  cases n with
  | zero => exact ⟨x, by rw [A.zero_shell x, map_zero]⟩
  | succ n =>
    refine A.realize_half (Nat.succ_pos n) _ ?_ ?_
    · rw [← map_pow, A.shell_square, map_neg, map_natCast]
    · obtain ⟨a, y, hy⟩ := A.half x.val
      exact ⟨a, conjugate g y, by rw [hy, map_add, map_zsmul, map_one, map_nsmul]⟩

def act (g : A.Rˣ) (x : A.Shell n) : A.Shell n :=
  (A.exists_conjugate g x).choose

theorem act_spec (g : A.Rˣ) (x : A.Shell n) :
    A.ι (A.act g x).val = (g : A.R) * A.ι x.val * ↑g⁻¹ :=
  (A.exists_conjugate g x).choose_spec

instance shellMulAction (n : ℕ) : MulAction A.Rˣ (A.Shell n) where
  smul := A.act
  one_smul x := by
    change A.act 1 x = x
    apply Subtype.ext
    apply A.inj
    simp [A.act_spec]
  mul_smul g h x := by
    change A.act (g * h) x = A.act g (A.act h x)
    apply Subtype.ext
    apply A.inj
    simp only [A.act_spec, Units.val_mul, mul_inv_rev, mul_assoc]

theorem smul_apply (g : A.Rˣ) (x : A.Shell n) :
    A.ι (g • x).val = (g : A.R) * A.ι x.val * ↑g⁻¹ :=
  A.act_spec g x

/-- The geometric stabilizer is exactly the centralizer in the unit group. -/
theorem smul_eq_iff (g : A.Rˣ) (x : A.Shell n) :
    g • x = x ↔ Commute (g : A.R) (A.ι x.val) := by
  rw [Subtype.ext_iff, ← A.inj.eq_iff, A.smul_apply]
  change _ ↔ (g : A.R) * A.ι x.val = A.ι x.val * (g : A.R)
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (· * (g : A.R)) h
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

instance shellNeg (n : ℕ) : InvolutiveNeg (A.Shell n) where
  neg x := ⟨-x.val, by
    rw [mem_shellIndices, Submodule.coe_neg, norm_neg]
    exact (mem_shellIndices A.hN n x.val).mp x.property⟩
  neg_neg x := by
    apply Subtype.ext
    exact neg_neg x.val

@[simp] theorem neg_val (x : A.Shell n) : (-x).val = -x.val := rfl

theorem ι_neg (x : A.Shell n) : A.ι (-x).val = -A.ι x.val :=
  map_neg A.ι x.val

theorem smul_neg (g : A.Rˣ) (x : A.Shell n) : g • (-x) = -(g • x) := by
  apply Subtype.ext
  apply A.inj
  rw [A.smul_apply, A.ι_neg, A.ι_neg, A.smul_apply, mul_neg, neg_mul]

/-- Conjugacy classes of lattice vectors on a norm shell. -/
abbrev ShellOrbit (n : ℕ) := MulAction.orbitRel.Quotient A.Rˣ (A.Shell n)

def negateOrbit : A.ShellOrbit n → A.ShellOrbit n :=
  Quotient.map (fun x : A.Shell n => -x) (by
    rintro x y ⟨g, hg⟩
    exact ⟨g, (A.smul_neg g y).trans (congrArg Neg.neg hg)⟩)

theorem negateOrbit_mk (x : A.Shell n) :
    A.negateOrbit (Quotient.mk'' x) = Quotient.mk'' (-x) := rfl

instance shellOrbitNeg (n : ℕ) : InvolutiveNeg (A.ShellOrbit n) where
  neg := A.negateOrbit
  neg_neg o := by
    induction o using Quotient.inductionOn' with
    | _ x => rw [A.negateOrbit_mk, A.negateOrbit_mk, neg_neg]

@[simp] theorem neg_mk (x : A.Shell n) :
    -(Quotient.mk'' x : A.ShellOrbit n) = Quotient.mk'' (-x) := rfl

/-- Negating the orbit carries any chosen representative to the conjugacy
class of its negative. No equivariance of `Quotient.out` is required. -/
theorem neg_out (o : A.ShellOrbit n) : ∃ g : A.Rˣ, g • (-o.out) = (-o).out := by
  have he : (Quotient.mk'' ((-o).out) : A.ShellOrbit n) = Quotient.mk'' (-o.out) := by
    rw [Quotient.out_eq', ← A.neg_mk, Quotient.out_eq']
  exact Quotient.exact' he

theorem neg_out_ι (o : A.ShellOrbit n) :
    ∃ g : A.Rˣ, A.ι (-o).out.val = (g : A.R) * (-A.ι o.out.val) * ↑g⁻¹ := by
  obtain ⟨g, hg⟩ := A.neg_out o
  exact ⟨g, by rw [← hg, A.smul_apply, A.ι_neg]⟩

open Orientations

/-- An integral embedding is already determined by its trace-zero generator. -/
theorem cm_ext {c : ℤ} {f g : CMOrder c →ₐ[ℤ] A.R}
    (h : f (2 * QuadraticAlgebra.omega - 1) = g (2 * QuadraticAlgebra.omega - 1)) :
    f = g := by
  have : IsDomain A.R := NoZeroDivisors.to_isDomain A.R
  apply QuadraticAlgebra.algHom_ext
  simp only [map_sub, map_mul, map_ofNat, map_one] at h
  exact mul_left_cancel₀ (by norm_num : (2 : A.R) ≠ 0) (sub_left_inj.mp h)

variable (hn : 0 < n) (c : ℤ) (hc : 1 - 4 * c = -(n : ℤ)) (hnegative : 1 - 4 * c < -4)

/-- Conjugating a lattice point conjugates its entire quadratic order embedding. -/
theorem equiv_smul_apply (g : A.Rˣ) (x : A.Shell n) (t : CMOrder c) :
    A.equiv hn c hc hnegative (g • x) t =
      (g : A.R) * A.equiv hn c hc hnegative x t * ↑g⁻¹ := by
  have he : A.equiv hn c hc hnegative (g • x) =
      (conjugate g).toIntAlgHom.comp (A.equiv hn c hc hnegative x) := by
    apply A.cm_ext
    rw [AlgHom.comp_apply, A.equiv_apply, A.equiv_apply, A.smul_apply]
    rfl
  rw [he]
  rfl

/-- The nontrivial quadratic involution sends the trace-zero generator
to its negative, so the involution on embeddings is exactly shell negation. -/
theorem equiv_neg (x : A.Shell n) :
    A.equiv hn c hc hnegative (-x) =
      (A.equiv hn c hc hnegative x).comp QuadraticAlgebra.starAlgEquiv.toAlgHom := by
  have hs : star (QuadraticAlgebra.omega : CMOrder c) = 1 - QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext
    · change (0 : ℤ) + 1 * 1 = 1 - 0
      norm_num
    · change -(1 : ℤ) = 0 - 1
      norm_num
  have he : star (2 * QuadraticAlgebra.omega - 1 : CMOrder c) =
      -(2 * QuadraticAlgebra.omega - 1) := by
    rw [star_sub, star_mul, hs, star_ofNat, star_one]
    ring
  apply A.cm_ext
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuadraticAlgebra.starAlgEquiv_apply, he,
    map_neg, A.equiv_apply, A.equiv_apply, A.ι_neg]

theorem equiv_neg_apply (x : A.Shell n) (t : CMOrder c) :
    A.equiv hn c hc hnegative (-x) t = A.equiv hn c hc hnegative x (star t) := by
  rw [A.equiv_neg]
  rfl

/-- A single unit compares the two representative embeddings on every
element of the quadratic order. -/
theorem equiv_neg_out (o : A.ShellOrbit n) :
    ∃ g : A.Rˣ, ∀ t : CMOrder c, A.equiv hn c hc hnegative (-o).out t =
      (g : A.R) * A.equiv hn c hc hnegative o.out (star t) * ↑g⁻¹ := by
  obtain ⟨g, hg⟩ := A.neg_out o
  refine ⟨g, fun t => ?_⟩
  rw [← hg, A.equiv_smul_apply, A.equiv_neg_apply]

#print axioms shellMulAction
#print axioms smul_apply
#print axioms smul_eq_iff
#print axioms shellNeg
#print axioms smul_neg
#print axioms shellOrbitNeg
#print axioms neg_mk
#print axioms neg_out
#print axioms neg_out_ι
#print axioms equiv_smul_apply
#print axioms equiv_neg_apply
#print axioms equiv_neg_out

end PrimeTwists.OrderLattice
