module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite theta transformation in §5

For the lattice Λ, take V = Λ♯/cΛ, H = Λ♯/Λ and A = ℚ/ℤ.  The quadratic maps
are Q/c on V and Q on H, both modulo ℤ. The natural projection is denoted by
π. The periodic weight lives on L'/Λ inside H and is extended by zero. Its
support is isotropic because L' is integral for Q.

The finite argument uses a nondegenerate discriminant pairing and a faithful
additive character. It derives cancellation and square completion from these
data. The theorem `transformation` proves the pointwise slash identity on the
upper half-plane. It takes as inputs the construction of the finite lattice
data, isotropic support and the scalar rule for the weights, summability,
raw Poisson summation, the unweighted rank-four transformation, and the
presentation of the function by the periodic series. The arithmetic inputs
are the level divisibilities, rational determinant square classes, and the
stated values and sign rule of η. The separate theorem `parity_of_detection`
derives the sign at -1 from a nonzero coefficient on a finite norm shell.

For positive determinants and even level the symbol at the odd denominator
d is the Jacobi symbol at |d|. Identification with a Dirichlet character
of the indicated modulus, Fourier convolution, and holomorphy at cusps
remain external to this file.
-/

namespace PrimeTwists.Transformation

open QuadraticMap

variable {R : Type*} [Field R] {a b c d : ℤ}

/-- Finite quadratic data at a multiple c of the level. Each lattice may
have a different discriminant group and a different refinement. -/
structure Cosets (R : Type*) [Field R] (c : ℤ) where
  V : Type
  H : Type
  A : Type
  [groupV : AddCommGroup V]
  [groupH : AddCommGroup H]
  [groupA : AddCommGroup A]
  [finiteV : Fintype V]
  [finiteH : Fintype H]
  [decH : DecidableEq H]
  π : V →+ H
  onto : Function.Surjective π
  q : QuadraticMap ℤ V A
  qH : QuadraticMap ℤ H A
  scale : ∀ x, c • q x = qH (π x)
  level : ∀ h, c • qH h = 0
  duality : ∀ h, (∀ k, polar qH h k = 0) → h = 0
  e : AddChar A R
  faithful : Function.Injective e

attribute [instance] Cosets.groupV Cosets.groupH Cosets.groupA
  Cosets.finiteV Cosets.finiteH Cosets.decH

/-- The determinant condition makes a and d inverse on any c-torsion group. -/
theorem inverse_smul {G : Type*} [AddCommGroup G] (det : a * d - b * c = 1)
    (x : G) (hx : c • x = 0) : a • d • x = x := by
  rw [smul_smul, sub_eq_iff_eq_add.mp det, add_smul, one_smul, mul_smul, hx, smul_zero, add_zero]

namespace Cosets

variable (C : Cosets R c)

/-- The exponent of the discriminant group divides the level. -/
theorem kill (h : C.H) : c • h = 0 := by
  apply C.duality
  intro k
  rw [polar_smul_left, polar, smul_sub, smul_sub, C.level, C.level, C.level, sub_zero, sub_zero]

theorem scale_polar (x y : C.V) : c • polar C.q x y = polar C.qH (C.π x) (C.π y) := by
  rw [polar, polar, smul_sub, smul_sub, C.scale, C.scale, C.scale, map_add]

theorem q_period (u : C.V) : C.q (c • u) = 0 := by
  rw [C.q.map_smul, mul_smul, C.scale, C.level]

/-- The d-phase is included in the summand of the inner Gauss sum. -/
def phase (a d : ℤ) (x y : C.V) : C.A :=
  a • C.q x + polar C.q y x + d • C.q y

/-- Translating by c u multiplies each summand by a character of u. -/
theorem phase_translate (a d : ℤ) (x y u : C.V) :
    C.phase a d (x + c • u) y =
      C.phase a d x y + polar C.qH (a • C.π x + C.π y) (C.π u) := by
  unfold phase
  rw [QuadraticMap.map_add C.q, C.q_period, add_zero, polar_add_right, polar_smul_right,
    polar_smul_right, C.scale_polar, C.scale_polar, polar_add_left, polar_smul_left, smul_add]
  abel

/-- The sum over the fiber of π above h. -/
def kernel (a d : ℤ) (h : C.H) (y : C.V) : R :=
  ∑ x : C.V, if C.π x = h then C.e (C.phase a d x y) else 0

/-- Translation by c u is a permutation of the fiber. -/
theorem kernel_translate (a d : ℤ) (h : C.H) (y u : C.V) :
    C.kernel a d h y = C.kernel a d h y * C.e (polar C.qH (a • h + C.π y) (C.π u)) := by
  unfold kernel
  rw [Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (c • u)) _ _ (fun x => ?_)
  change _ = if C.π (x + c • u) = h then C.e (C.phase a d (x + c • u) y) else 0
  rw [map_add, map_zsmul, C.kill, add_zero]
  by_cases hx : C.π x = h
  · rw [ite_eq_left hx, ite_eq_left hx, C.phase_translate, hx, AddChar.map_add_eq_mul]
  · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]

/-- A nonzero sum forces the frequency class to be -a h. -/
theorem kernel_vanish (a d : ℤ) (h : C.H) (y : C.V) (bad : C.π y ≠ -(a • h)) :
    C.kernel a d h y = 0 := by
  by_contra hn
  apply bad
  rw [eq_neg_iff_add_eq_zero, add_comm]
  apply C.duality
  intro k
  obtain ⟨u, rfl⟩ := C.onto k
  apply C.faithful
  rw [AddChar.map_zero_eq_one]
  exact (mul_eq_left₀ hn).mp (C.kernel_translate a d h y u).symm

/-- Isotropy of h implies integrality of Q(y) and B(y,x)
when the frequency survives and π x = h. -/
theorem integral {h : C.H} {x y : C.V} (iso : C.qH h = 0)
    (hx : C.π x = h) (hy : C.π y = -(a • h)) :
    c • C.q y = 0 ∧ c • polar C.q y x = 0 := by
  constructor
  · rw [C.scale, hy, C.qH.map_neg, C.qH.map_smul, iso, smul_zero]
  · rw [C.scale_polar, hx, hy, polar_neg_left, polar_smul_left, polar_self, iso,
      smul_zero, smul_zero, neg_zero]

/-- Completing the square uses ad - bc = 1, with both error terms killed
modulo ℤ. The calculation is in the group of phases, before applying e. -/
theorem complete_square (det : a * d - b * c = 1) {h : C.H} {x y : C.V}
    (iso : C.qH h = 0) (hx : C.π x = h) (hy : C.π y = -(a • h)) :
    C.phase a d x y = a • C.q (x + d • y) := by
  obtain ⟨hq, hB⟩ := C.integral iso hx hy
  unfold phase
  rw [QuadraticMap.map_add C.q, C.q.map_smul, mul_smul, polar_smul_right,
    polar_comm C.q x y, smul_add, smul_add, inverse_smul det _ hB,
    smul_comm a d (d • C.q y), inverse_smul det _ hq]
  abel

/-- The surviving frequency gives a bijection to the zero fiber. -/
theorem translate_fiber (det : a * d - b * c = 1) {h : C.H} {y : C.V}
    (hy : C.π y = -(a • h)) (x : C.V) :
    C.π (x + d • y) = 0 ↔ C.π x = h := by
  rw [map_add, map_zsmul, hy, smul_neg, smul_comm d a, inverse_smul det _ (C.kill h),
    ← sub_eq_add_neg, sub_eq_zero]

/-- The residual Gauss sum on Λ/cΛ is independent of h and y. -/
def gauss (a : ℤ) : R :=
  ∑ x : C.V, if C.π x = 0 then C.e (a • C.q x) else 0

/-- Exact evaluation of the phase kernel at every frequency. -/
theorem kernel_eq (det : a * d - b * c = 1) (h : C.H) (iso : C.qH h = 0) (y : C.V) :
    C.kernel a d h y = if C.π y = -(a • h) then C.gauss a else 0 := by
  by_cases hy : C.π y = -(a • h)
  · rw [ite_eq_left hy, kernel, gauss]
    refine Fintype.sum_equiv (Equiv.addRight (d • y)) _ _ (fun x => ?_)
    change _ = if C.π (x + d • y) = 0 then C.e (a • C.q (x + d • y)) else 0
    simp only [C.translate_fiber det hy x]
    by_cases hx : C.π x = h
    · rw [ite_eq_left hx, ite_eq_left hx, C.complete_square det iso hx hy]
    · rw [ite_eq_right hx, ite_eq_right hx]
  · rw [ite_eq_right hy, C.kernel_vanish a d h y hy]

/-- The literal inner sum in the Poisson formula, before absorption of
the d-phase. -/
def inner (a : ℤ) (h : C.H) (y : C.V) : R :=
  ∑ x : C.V, if C.π x = h then C.e (a • C.q x + polar C.q y x) else 0

theorem absorb (a d : ℤ) (h : C.H) (y : C.V) :
    C.e (d • C.q y) * C.inner a h y = C.kernel a d h y := by
  unfold inner kernel
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [ite_mul, zero_mul, phase, AddChar.map_add_eq_mul C.e (_ + _) (d • C.q y)]

/-- Multiplication by a permutes the *whole* discriminant group with inverse d. -/
def perm (det : a * d - b * c = 1) : Equiv.Perm C.H where
  toFun h := a • h
  invFun h := d • h
  left_inv h := by
    change d • a • h = h
    rw [smul_comm d a, inverse_smul det _ (C.kill h)]
  right_inv h := inverse_smul det _ (C.kill h)

/-- The eigenvalue on the weights is evaluated at d, the inverse of the
scalar used on the transformed theta functions. -/
theorem reindex (det : a * d - b * c = 1) (weight f : C.H → R) (η : R)
    (scalar : ∀ h, weight (d • h) = η * weight h) :
    (∑ h, weight h * f (a • h)) = η * ∑ h, weight h * f h := by
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (C.perm det).symm _ _ (fun h => ?_)
  change _ = weight (d • h) * f (a • d • h)
  rw [scalar, inverse_smul det _ (C.kill h), mul_assoc]

end Cosets

section Frequencies

variable {K : Type*} [NormedField K]
variable {Y : Type*} [AddCommGroup Y]

namespace Cosets

variable (C : Cosets K c)

/-- Here Y is the dual lattice and r is reduction modulo cΛ.
Only the projection to H is used to select the coset. -/
noncomputable def theta (r : Y →+ C.V) (w : Y → K) (h : C.H) : K :=
  ∑' y : Y, if C.π (r y) = h then w y else 0

/-- Evenness of the Gaussian identifies opposite cosets. -/
theorem theta_neg (r : Y →+ C.V) (w : Y → K) (even : ∀ y, w (-y) = w y) (h : C.H) :
    C.theta r w (-h) = C.theta r w h := by
  unfold theta
  rw [← (Equiv.neg Y).tsum_eq (fun y => if C.π (r y) = -h then w y else 0)]
  refine tsum_congr (fun y => ?_)
  change (if C.π (r (-y)) = -h then w (-y) else 0) = _
  simp only [map_neg, neg_inj, even]

/-- Evaluation of the frequency sum in the Poisson expansion. -/
theorem poisson_sum (det : a * d - b * c = 1) (r : Y →+ C.V) (w : Y → K)
    (even : ∀ y, w (-y) = w y) (h : C.H) (iso : C.qH h = 0) :
    (∑' y : Y, w y * C.kernel a d h (r y)) = C.gauss a * C.theta r w (a • h) := by
  rw [← C.theta_neg r w even (a • h), theta, ← tsum_mul_left]
  refine tsum_congr (fun y => ?_)
  rw [C.kernel_eq det h iso (r y)]
  split
  · exact mul_comm _ _
  · rw [mul_zero, mul_zero]

/-- The original periodic series, before decomposition into cosets. -/
noncomputable def weighted (r : Y →+ C.V) (weight : C.H → K) (w : Y → K) : K :=
  ∑' y : Y, weight (C.π (r y)) * w y

/-- Decompose a periodic series into a finite sum over all cosets.
The zero extension of the weight removes the unwanted fibers. -/
theorem weighted_eq [CompleteSpace K] (r : Y →+ C.V) (weight : C.H → K)
    (w : Y → K) (hw : Summable w) :
    C.weighted r weight w = ∑ h, weight h * C.theta r w h := by
  let f (h : C.H) (y : Y) := weight h * (if C.π (r y) = h then w y else 0)
  have sf : ∀ h ∈ Finset.univ, Summable (f h) := by
    intro h _
    have hi := (hw.indicator {y | C.π (r y) = h}).mul_left (weight h)
    refine hi.congr (fun y => ?_)
    by_cases hy : C.π (r y) = h <;> simp [f, Set.indicator, hy]
  calc
    _ = ∑' y, ∑ h, f h y := by
      refine tsum_congr (fun y => ?_)
      simp only [f, mul_ite, mul_zero, Fintype.sum_ite_eq]
    _ = ∑ h, ∑' y, f h y := Summable.tsum_finsetSum sf
    _ = _ := Finset.sum_congr rfl (fun _ _ => tsum_mul_left)

end Cosets

/-- Analytic and lattice inputs for a fixed matrix. For the application
Z is the upper half-plane, γ acts by fractional linear transformation,
j z = (c z + d)⁻², w z y = e(zQ(y)), and κ is the unweighted Kronecker
symbol at d. The Poisson identity includes its raw finite sum. No
transformation law on nonzero cosets is an input. -/
structure Expansion (K : Type*) [NormedField K] (Z : Type*) (a c d : ℤ)
    (γ : Z → Z) (j : Z → K) (κ : K) where
  C : Cosets K c
  Y : Type
  [groupY : AddCommGroup Y]
  r : Y →+ C.V
  w : Z → Y → K
  even : ∀ z y, w z (-y) = w z y
  summable : ∀ z, Summable (w z)
  factor : K
  poisson : ∀ z h, C.qH h = 0 →
    j z * C.theta r (w (γ z)) h =
      factor * ∑' y, (w z y * C.e (d • C.q (r y))) * C.inner a h (r y)
  unweighted : ∀ z, j z * C.theta r (w (γ z)) 0 = κ * C.theta r (w z) 0
  witness : ∃ z, C.theta r (w z) 0 ≠ 0

attribute [instance] Expansion.groupY

variable {Z : Type*} {γ : Z → Z} {j : Z → K} {κ η : K}

namespace Expansion

variable (E : Expansion K Z a c d γ j κ)

/-- Only the unweighted Gauss sum remains after summing in the dual lattice. -/
theorem reduce (det : a * d - b * c = 1) (z : Z) (h : E.C.H) (iso : E.C.qH h = 0) :
    j z * E.C.theta E.r (E.w (γ z)) h =
      (E.factor * E.C.gauss a) * E.C.theta E.r (E.w z) (a • h) := by
  rw [E.poisson z h iso, mul_assoc E.factor, ← E.C.poisson_sum det E.r (E.w z) (E.even z) h iso]
  congr 1
  refine tsum_congr (fun y => ?_)
  rw [mul_assoc, E.C.absorb]

/-- Compare at a *single* point where the unweighted series is nonzero.
There is no assumption that the theta function has no zeros. -/
theorem gauss_character (det : a * d - b * c = 1) :
    E.factor * E.C.gauss a = κ := by
  obtain ⟨z, hz⟩ := E.witness
  have hh := E.reduce det z 0 E.C.qH.map_zero
  rw [E.unweighted, smul_zero] at hh
  exact mul_right_cancel₀ hz hh.symm

/-- Transformation of an individual integral coset. -/
theorem transform_coset (det : a * d - b * c = 1) (z : Z) (h : E.C.H)
    (iso : E.C.qH h = 0) :
    j z * E.C.theta E.r (E.w (γ z)) h = κ * E.C.theta E.r (E.w z) (a • h) := by
  rw [E.reduce det z h iso, E.gauss_character det]

/-- A periodic weight supported on integral cosets and transforming by η(d)
has theta series transforming by η(d) times the unweighted character. -/
theorem transform_weighted [CompleteSpace K] (det : a * d - b * c = 1)
    (weight : E.C.H → K) (support : ∀ h, weight h ≠ 0 → E.C.qH h = 0)
    (scalar : ∀ h, weight (d • h) = η * weight h) (z : Z) :
    j z * E.C.weighted E.r weight (E.w (γ z)) =
      (η * κ) * E.C.weighted E.r weight (E.w z) := by
  rw [E.C.weighted_eq E.r weight _ (E.summable (γ z)),
    E.C.weighted_eq E.r weight _ (E.summable z), mul_comm η κ, mul_assoc κ,
    ← E.C.reindex det weight _ η scalar, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hw : weight h = 0
  · rw [hw, zero_mul, zero_mul, mul_zero, mul_zero]
  · rw [mul_left_comm (j z), E.transform_coset det z h (support h hw), mul_left_comm (weight h)]

end Expansion

end Frequencies

section Characters

/-- Detection on a single shell forces the sign at -1. The shell and
quadratic form may vary with the index of the lattice. -/
theorem parity_of_detection {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] (Q : ∀ i, QuadraticMap ℤ (X i) ℤ)
    (n : ℤ) (shell : ∀ i, Finset (X i)) (mem : ∀ i x, x ∈ shell i ↔ Q i x = n)
    (weight : ∀ i, X i → R) (coeff : ι → R) (sign : R)
    (scalar : ∀ i x, weight i (-x) = sign * weight i x)
    (detected : (∑ i, coeff i * ∑ x ∈ shell i, weight i x) ≠ 0) :
    sign = 1 := by
  apply (mul_eq_right₀ detected).mp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_left_comm sign (coeff i), Finset.mul_sum]
  congr 1
  refine Finset.sum_equiv (Equiv.neg (X i)) (fun x => ?_) (fun x _ => ?_)
  · change x ∈ shell i ↔ -x ∈ shell i
    rw [mem, mem, (Q i).map_neg]
  · exact (scalar i x).symm

/-- For c even the denominator d is odd. For a positive determinant,
the Kronecker value at d is therefore the Jacobi value at |d|. -/
theorem odd_denominator (det : a * d - b * c = 1) (hc : Even c) : Odd d := by
  rw [← Int.not_even_iff_odd]
  intro he
  apply Int.not_even_one
  rw [← det]
  exact (he.mul_left a).sub (hc.mul_left b)

/-- All factors supported on primes dividing c are coprime to d.
A divisibility by a power allows arbitrary conductor exponents. -/
theorem gcd_supported (det : a * d - b * c = 1) {x : ℤ}
    (support : ∃ n : ℕ, x ∣ c ^ n) : x.gcd (↑d.natAbs : ℤ) = 1 := by
  obtain ⟨n, hn⟩ := support
  have cp : IsCoprime c d := ⟨-b, a, by rw [← det]; ring⟩
  have hp : IsCoprime (c ^ n) d := cp.pow_left
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs]
  apply Int.gcd_eq_one_iff.mpr
  intro t htx htd
  exact Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp hp) t (dvd_trans htx hn) htd

/-- Two positive integral determinants in one rational square class
have square product. The Jacobi factors at units agree. -/
theorem jacobi_square_class {x y : ℤ} {m : ℕ} (hx : x.gcd m = 1)
    (hy : y.gcd m = 1) (square : IsSquare (x * y)) :
    jacobiSym x m = jacobiSym y m := by
  obtain ⟨t, ht⟩ := square
  have hprod : jacobiSym x m * jacobiSym y m = jacobiSym t m ^ 2 := by
    rw [← jacobiSym.mul_left, ht, jacobiSym.mul_left, pow_two]
  have hn : jacobiSym t m ≠ 0 := by
    intro hz
    have hz' : jacobiSym x m * jacobiSym y m = 0 := by rw [hprod, hz, pow_two, zero_mul]
    exact mul_ne_zero (jacobiSym.ne_zero hx) (jacobiSym.ne_zero hy) hz'
  apply mul_right_cancel₀ (jacobiSym.ne_zero hy)
  rw [hprod, ← pow_two, jacobiSym.sq_one hy]
  rcases (jacobiSym.trichotomy t m).resolve_left hn with h | h <;> rw [h] <;> rfl

/-- Removing L⁸ and replacing the ternary determinant by a representative
g of its square class preserves the multiplier. In §5, u = 2 A M. -/
theorem jacobi_invariant (det : a * d - b * c = 1) {L G g : ℤ} (u : ℤ)
    (hL : L ∣ c) (hG : ∃ n : ℕ, G ∣ c ^ n) (hg : ∃ n : ℕ, g ∣ c ^ n)
    (square : IsSquare (G * g)) :
    jacobiSym (L ^ 8 * (u * G)) d.natAbs = jacobiSym (u * g) d.natAbs := by
  have hL' := gcd_supported det (x := L) ⟨1, by rw [pow_one]; exact hL⟩
  have hp : jacobiSym L d.natAbs ^ 8 = 1 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, jacobiSym.sq_one hL', one_pow]
  rw [jacobiSym.mul_left, jacobiSym.pow_left, hp, one_mul, jacobiSym.mul_left,
    jacobiSym.mul_left, jacobi_square_class (gcd_supported det hG) (gcd_supported det hg) square]

end Characters

/-- Clearing a rational square-class identity requires no choice of
denominators prime to the level. -/
theorem square_product {G g : ℤ} (hg : g ≠ 0) (ratio : IsSquare ((G : ℚ) / g)) :
    IsSquare (G * g) := by
  obtain ⟨r, hr⟩ := ratio
  have hg' : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg
  rw [← Rat.isSquare_intCast_iff, Int.cast_mul, (div_eq_iff hg').mp hr]
  exact ⟨r * g, by ring⟩

/-- The character value ξ(d) on the allowed odd denominators, with
u = 2 A M and g a fixed positive ternary determinant. -/
def multiplier (η : ℤ → R) (u g d : ℤ) : R :=
  η d * (jacobiSym (u * g) d.natAbs : R)

theorem multiplier_mul (η : ℤ → R) (u g x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hmul : η (x * y) = η x * η y) :
    multiplier η u g (x * y) = multiplier η u g x * multiplier η u g y := by
  unfold multiplier
  rw [hmul, Int.natAbs_mul, jacobiSym.mul_right' _ (Int.natAbs_ne_zero.mpr hx)
    (Int.natAbs_ne_zero.mpr hy), Int.cast_mul]
  ring

/-- Negating the matrix leaves the multiplier unchanged once the
detected weight has even parity. -/
theorem multiplier_neg (η : ℤ → R) (u g d : ℤ) (hs : η (-1) = 1)
    (hmul : η (-1 * d) = η (-1) * η d) :
    multiplier η u g (-d) = multiplier η u g d := by
  rw [neg_one_mul, hs, one_mul] at hmul
  unfold multiplier
  rw [hmul, Int.natAbs_neg]

section Family

variable {K : Type*} [NormedField K] [CompleteSpace K] {Z : Type*}
  {γ : Z → Z} {j : Z → K} {ι : Type*} [Fintype ι]

/-- The weighted sum over a family of lattices has one common
character. Each term has its own dual lattice, discriminant group,
refined quadratic form, Gaussian and unweighted determinant. -/
theorem common_character (det : a * d - b * c = 1)
    (L u g : ℤ) (G : ι → ℤ)
    (hL : L ∣ c) (hg : ∃ n : ℕ, g ∣ c ^ n)
    (hG : ∀ i, ∃ n : ℕ, G i ∣ c ^ n)
    (hg0 : g ≠ 0) (ratio : ∀ i, IsSquare ((G i : ℚ) / g))
    (η : ℤ → K)
    (E : ∀ i, Expansion K Z a c d γ j (jacobiSym (L ^ 8 * (u * G i)) d.natAbs : K))
    (weight : ∀ i, (E i).C.H → K) (coeff : ι → K)
    (support : ∀ i h, weight i h ≠ 0 → (E i).C.qH h = 0)
    (scalar : ∀ i h, weight i (d • h) = η d * weight i h) (z : Z) :
    j z * (∑ i, coeff i * (E i).C.weighted (E i).r (weight i) ((E i).w (γ z))) =
      multiplier η u g d *
        ∑ i, coeff i * (E i).C.weighted (E i).r (weight i) ((E i).w z) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : η d * (jacobiSym (L ^ 8 * (u * G i)) d.natAbs : K) = multiplier η u g d := by
    rw [jacobi_invariant det u hL (hG i) hg (square_product hg0 (ratio i)), multiplier]
  rw [mul_left_comm (j z) (coeff i),
    (E i).transform_weighted det (weight i) (support i) (scalar i) z, hi,
    mul_left_comm (coeff i)]

end Family

section ComplexSeries

open Complex

/-- The exponential e(z t) appearing in the lattice series. -/
noncomputable def gaussian (z : ℂ) (t : ℚ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * z * t)

/-- The quadratic Gaussian gives the evenness input of Expansion. -/
theorem gaussian_even {Y : Type*} [AddCommGroup Y] (Q : QuadraticMap ℤ Y ℚ)
    (z : ℂ) (y : Y) : gaussian z (Q (-y)) = gaussian z (Q y) := by
  rw [Q.map_neg]

theorem gaussian_pos (t : ℚ) : 0 < (gaussian I t).re := by
  have he : 2 * (Real.pi : ℂ) * I * I * t = ((-2 * Real.pi * (t : ℝ) : ℝ) : ℂ) := by
    rw [mul_assoc _ I I, I_mul_I]
    push_cast
    ring
  rw [gaussian, he, Complex.exp_ofReal_re]
  exact Real.exp_pos _

/-- A summable Gaussian at i supplies the nonzero point required in the
unweighted comparison, since the zero vector belongs to the zero fiber. -/
theorem gaussian_witness {Y : Type*} [AddCommGroup Y] (C : Cosets ℂ c)
    (r : Y →+ C.V) (Q : Y → ℚ) (hs : Summable (fun y => gaussian I (Q y))) :
    C.theta r (fun y => gaussian I (Q y)) 0 ≠ 0 := by
  let f (y : Y) := if C.π (r y) = 0 then gaussian I (Q y) else 0
  have hf : Summable f := by
    refine (hs.indicator {y | C.π (r y) = 0}).congr (fun y => ?_)
    by_cases hy : C.π (r y) = 0 <;> simp [f, Set.indicator, hy]
  have hpos : 0 < (∑' y, f y).re := by
    rw [Complex.re_tsum hf]
    have hr : Summable (fun y => (f y).re) := hf.mapL Complex.reCLM
    apply hr.tsum_pos _ (0 : Y)
    · simpa [f] using gaussian_pos (Q 0)
    · intro y
      dsimp only [f]
      split
      · exact (gaussian_pos (Q y)).le
      · exact le_rfl
  intro hz
  change (∑' y, f y) = 0 at hz
  rw [hz, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- Unit-periodicity of the exponential at integral frequencies. -/
theorem gaussian_period (z : ℂ) (k n : ℤ) :
    gaussian (z + k) (n : ℚ) = gaussian z (n : ℚ) := by
  unfold gaussian
  rw [show 2 * (Real.pi : ℂ) * I * (z + (k : ℂ)) * ((n : ℚ) : ℂ) =
    2 * (Real.pi : ℂ) * I * z * ((n : ℚ) : ℂ) +
      ((k * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Only frequencies with a nonzero weight have to be integral. -/
theorem weighted_period {Y : Type*} (Q : Y → ℚ) (weight : Y → ℂ)
    (integral : ∀ y, weight y ≠ 0 → ∃ n : ℤ, Q y = n) (z : ℂ) (k : ℤ) :
    (∑' y, weight y * gaussian (z + k) (Q y)) = ∑' y, weight y * gaussian z (Q y) := by
  refine tsum_congr (fun y => ?_)
  by_cases hw : weight y = 0
  · rw [hw, zero_mul, zero_mul]
  · obtain ⟨n, hn⟩ := integral y hw
    rw [hn, gaussian_period]

/-- The weight-two slash expression on a determinant-one matrix. -/
noncomputable def slashTwo (a b c d : ℤ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((c : ℂ) * z + d) ^ 2)⁻¹ * F (((a : ℂ) * z + b) / ((c : ℂ) * z + d))

theorem slashTwo_neg (a b c d : ℤ) (F : ℂ → ℂ) (z : ℂ) :
    slashTwo (-a) (-b) (-c) (-d) F z = slashTwo a b c d F z := by
  unfold slashTwo
  simp only [Int.cast_neg, neg_mul, ← neg_add, neg_sq, neg_div_neg_eq]

/-- Extension from c positive to the entire congruence subgroup. The
statement is pointwise in z and makes no assertion at the cusps. -/
theorem extend_sign (P : ℤ) (F : ℂ → ℂ) (z : ℂ) (η : ℤ → ℂ) (u g : ℤ)
    (one : η 1 = 1) (sign : η (-1) = 1)
    (hmul : ∀ d, η (-1 * d) = η (-1) * η d)
    (period : ∀ k : ℤ, F (z + k) = F z)
    (positive : ∀ a b c d : ℤ, a * d - b * c = 1 → P ∣ c → 0 < c →
      slashTwo a b c d F z = multiplier η u g d * F z)
    (det : a * d - b * c = 1) (level : P ∣ c) :
    slashTwo a b c d F z = multiplier η u g d * F z := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [← slashTwo_neg, positive (-a) (-b) (-c) (-d) (by simpa using det)
      (dvd_neg.mpr level) (neg_pos.mpr hc), multiplier_neg η u g d sign (hmul d)]
  · subst c
    rw [mul_zero, sub_zero] at det
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp det with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [slashTwo, multiplier, one] using period b
    · have h := period (-b)
      simp only [Int.cast_neg] at h
      simp [slashTwo, multiplier, sign, div_neg]
      rw [add_comm, h]
  · exact positive a b c d det level hc

end ComplexSeries

section Matrices

open scoped MatrixGroups UpperHalfPlane

def matrix (det : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by simp [Matrix.det_fin_two, det]⟩

/-- The determinant-one action on the upper half-plane. -/
noncomputable def act (det : a * d - b * c = 1) (z : ℍ) : ℍ :=
  matrix det • z

theorem coe_act (det : a * d - b * c = 1) (z : ℍ) :
    (act det z : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
  unfold act
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [matrix]

noncomputable def slashFactor (c d : ℤ) (z : ℍ) : ℂ :=
  (((c : ℂ) * z + d) ^ 2)⁻¹

/-- Single-lattice inputs in the complex upper half-plane. In the
application Y is Λ♯, r is reduction, Q is the original rational quadratic
form, and weight is the periodic weight extended by zero. Only support,
the scalar action on the weights, summability, the explicit Poisson
formula and the *unweighted* transformation are needed beyond agreement
of the lattice and finite quadratic data. -/
structure LatticeInput (det : a * d - b * c = 1) (κ η : ℂ) where
  C : Cosets ℂ c
  Y : Type
  [groupY : AddCommGroup Y]
  r : Y →+ C.V
  Q : QuadraticMap ℤ Y ℚ
  weight : C.H → ℂ
  integral : ∀ y, C.qH (C.π (r y)) = 0 → ∃ n : ℤ, Q y = n
  support : ∀ h, weight h ≠ 0 → C.qH h = 0
  scalar : ∀ h, weight (d • h) = η * weight h
  summable : ∀ z : ℍ, Summable (fun y => gaussian z (Q y))
  factor : ℂ
  poisson : ∀ (z : ℍ) h, C.qH h = 0 →
    slashFactor c d z * C.theta r (fun y => gaussian (act det z) (Q y)) h =
      factor * ∑' y, (gaussian z (Q y) * C.e (d • C.q (r y))) * C.inner a h (r y)
  unweighted : ∀ z : ℍ, slashFactor c d z * C.theta r (fun y => gaussian (act det z) (Q y)) 0 =
    κ * C.theta r (fun y => gaussian z (Q y)) 0

attribute [instance] LatticeInput.groupY

namespace LatticeInput

variable {det : a * d - b * c = 1} {κ η : ℂ} (E : LatticeInput det κ η)

noncomputable def series (z : ℂ) : ℂ :=
  E.C.weighted E.r E.weight (fun y => gaussian z (E.Q y))

theorem periodic (z : ℂ) (k : ℤ) : E.series (z + k) = E.series z :=
  weighted_period E.Q (fun y => E.weight (E.C.π (E.r y)))
    (fun y hy => E.integral y (E.support _ hy)) z k

noncomputable def expansion : Expansion ℂ ℍ a c d (act det) (slashFactor c d) κ where
  C := E.C
  Y := E.Y
  r := E.r
  w := fun z y => gaussian z (E.Q y)
  even z := gaussian_even E.Q z
  summable := E.summable
  factor := E.factor
  poisson := E.poisson
  unweighted := E.unweighted
  witness := ⟨UpperHalfPlane.I, gaussian_witness E.C E.r E.Q (E.summable UpperHalfPlane.I)⟩

end LatticeInput

variable {ι : Type*} [Fintype ι]

/-- A presentation of the same function F by periodic lattice series
for a fixed matrix. The integral determinants G i can differ. -/
structure Presentation (F : ℂ → ℂ) (L u : ℤ) (G : ι → ℤ) (η : ℤ → ℂ)
    (det : a * d - b * c = 1) where
  data : ∀ i, LatticeInput det (jacobiSym (L ^ 8 * (u * G i)) d.natAbs : ℂ) (η d)
  coeff : ι → ℂ
  assemble : ∀ z : ℍ, F z = ∑ i, coeff i * (data i).series z

namespace Presentation

variable {F : ℂ → ℂ} {L u : ℤ} {G : ι → ℤ} {η : ℤ → ℂ} {det : a * d - b * c = 1}
  (D : Presentation F L u G η det)

include D

theorem period (z : ℍ) (k : ℤ) : F ((z : ℂ) + k) = F z := by
  let z' : ℍ := ⟨(z : ℂ) + k, by simp [z.im_pos]⟩
  change F z' = F z
  rw [D.assemble, D.assemble]
  exact Finset.sum_congr rfl (fun i _ => congrArg (D.coeff i * ·) ((D.data i).periodic z k))

theorem transform (g : ℤ) (hL : L ∣ c) (hg : ∃ n : ℕ, g ∣ c ^ n)
    (hG : ∀ i, ∃ n : ℕ, G i ∣ c ^ n) (hg0 : g ≠ 0)
    (ratio : ∀ i, IsSquare ((G i : ℚ) / g)) (z : ℍ) :
    slashTwo a b c d F z = multiplier η u g d * F z := by
  rw [slashTwo, ← coe_act det, D.assemble, D.assemble]
  exact common_character det L u g G hL hg hG hg0 ratio η
    (fun i => (D.data i).expansion) (fun i => (D.data i).weight) D.coeff
    (fun i => (D.data i).support) (fun i => (D.data i).scalar) z

end Presentation

/-- Full weight-two transformation on Γ₀(P). Supply the finite quadratic
models and raw analytic inputs only at matrices with positive lower-left
entry. The translation case follows from one such presentation. -/
theorem transformation (P L u g : ℤ) (G : ι → ℤ) (F : ℂ → ℂ) (η : ℤ → ℂ)
    (hP : 0 < P) (hL : L ∣ P) (hg : ∃ n : ℕ, g ∣ P ^ n)
    (hG : ∀ i, ∃ n : ℕ, G i ∣ P ^ n)
    (hg0 : g ≠ 0) (ratio : ∀ i, IsSquare ((G i : ℚ) / g))
    (one : η 1 = 1) (sign : η (-1) = 1) (hmul : ∀ d, η (-1 * d) = η (-1) * η d)
    (input : ∀ {a b c d : ℤ} (det : a * d - b * c = 1), P ∣ c → 0 < c →
      Nonempty (Presentation F L u G η det))
    (det : a * d - b * c = 1) (level : P ∣ c) (z : ℍ) :
    slashTwo a b c d F z = multiplier η u g d * F z := by
  obtain ⟨D₀⟩ := input (a := 1) (b := 0) (c := P) (d := 1) (by simp) (dvd_refl P) hP
  refine extend_sign P F z η u g one sign hmul (D₀.period z) ?_ det level
  intro a' b' c' d' hdet hc pos
  obtain ⟨D⟩ := input hdet hc pos
  have lift_dvd {x : ℤ} (hx : ∃ n : ℕ, x ∣ P ^ n) : ∃ n : ℕ, x ∣ c' ^ n := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, dvd_trans hn (pow_dvd_pow_of_dvd hc n)⟩
  exact D.transform g (dvd_trans hL hc) (lift_dvd hg) (fun i => lift_dvd (hG i)) hg0 ratio z

end Matrices

#print axioms Cosets.kernel_vanish
#print axioms Cosets.complete_square
#print axioms Cosets.kernel_eq
#print axioms Cosets.reindex
#print axioms Cosets.poisson_sum
#print axioms Cosets.weighted_eq
#print axioms Expansion.gauss_character
#print axioms Expansion.transform_coset
#print axioms Expansion.transform_weighted
#print axioms parity_of_detection
#print axioms odd_denominator
#print axioms jacobi_invariant
#print axioms square_product
#print axioms multiplier_mul
#print axioms multiplier_neg
#print axioms common_character
#print axioms gaussian_witness
#print axioms weighted_period
#print axioms extend_sign
#print axioms transformation

end PrimeTwists.Transformation
