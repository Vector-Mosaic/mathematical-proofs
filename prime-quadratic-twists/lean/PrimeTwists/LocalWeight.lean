module

public import PrimeTwists.GenusCharacter
public import PrimeTwists.ShellSupport
public import PrimeTwists.Frobenius

@[expose] public section

/-!
# The genus sign as a periodic lattice weight

The local reduction acts additively on a fixed torsion plane at each
prime of the discriminant. Only the retained vectors need give a nonzero
square-zero operator. Their pairing signs are independent of the chosen
vectors off the kernel. Periodicity follows from the characteristic of
the plane, and rescaling follows from the linearity of the action and
quadratic reciprocity. The comparison with a separate geometric shell
allows a different enumeration and different symplectic coordinates.
-/

namespace PrimeTwists

open Orientations LatticeTheta
open scoped Pointwise

noncomputable section

/-- Fixed Weil pairing exponents and additive reduction of lattice
vectors acting on the torsion planes. -/
structure SignData {H : Type} [CommGroup H] (D : Prescription GQ H) (δ : ℤ)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : Submodule ℤ V) where
  J : Type
  [indices : Fintype J]
  r : J → ℕ
  [primes : ∀ j, Fact (r j).Prime]
  index : J ≃ ↥δ.natAbs.primeFactors
  hr : ∀ j, r j = (index j).val
  B : ∀ j, LinearMap.BilinForm (ZMod (r j)) (Plane (r j))
  alt : ∀ j, (B j).IsAlt
  nd : ∀ j, (B j).Nondegenerate
  red : ∀ j, N →+ (Plane (r j) →ₗ[ZMod (r j)] Plane (r j))
  nil : ∀ j x, useful D δ.natAbs x → ∀ v, red j x (red j x v) = 0
  outside : ∀ j x, useful D δ.natAbs x → ∃ v, red j x v ≠ 0

attribute [instance] SignData.indices SignData.primes

namespace SignData

variable {H : Type} [CommGroup H] {D : Prescription GQ H} {δ : ℤ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {N : Submodule ℤ V}
    (S : SignData D δ N)

/-- A choice of auxiliary vector for each retained point. -/
def torsion (x : N) (hx : useful D δ.natAbs x) (j : S.J) : TorsionData (S.r j) where
  B := S.B j
  alt := S.alt j
  nd := S.nd j
  x := S.red j x
  nil := S.nil j x hx
  v := Classical.choose (S.outside j x hx)
  outside := Classical.choose_spec (S.outside j x hx)

/-- The integral sign with value zero off the permitted support. -/
def sign (x : N) : ℤ := by
  classical
  exact if hx : useful D δ.natAbs x then ∏ j, (S.torsion x hx j).sign else 0

theorem sign_of_useful (x : N) (hx : useful D δ.natAbs x) :
    S.sign x = ∏ j, (S.torsion x hx j).sign := by
  rw [sign, dite_eq_left hx]

theorem sign_of_not_useful (x : N) (hx : ¬ useful D δ.natAbs x) : S.sign x = 0 := by
  rw [sign, dite_eq_right hx]

theorem sign_sq (x : N) (hx : useful D δ.natAbs x) : S.sign x ^ 2 = 1 := by
  rw [S.sign_of_useful x hx, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun _ _ => TorsionData.sign_sq _

theorem prime_dvd (j : S.J) : S.r j ∣ δ.natAbs := by
  rw [S.hr]
  exact Nat.dvd_of_mem_primeFactors (S.index j).property

/-- An arbitrary vector outside the kernel gives the same local sign. -/
theorem torsion_sign_eq (x : N) (hx : useful D δ.natAbs x) (j : S.J)
    (v : Plane (S.r j)) (hv : S.red j x v ≠ 0) :
    (S.torsion x hx j).sign = localSign (S.B j) (S.red j x) v := by
  change localSign (S.B j) (S.red j x) (S.torsion x hx j).v = _
  have hv' : S.red j x (S.torsion x hx j).v ≠ 0 := (S.torsion x hx j).outside
  exact localSign_independent (plane_dimension (S.r j)) (S.alt j) (S.nil j x hx) hv hv'

/-- The characteristic of each plane kills the image of l times the lattice. -/
theorem red_periodic {l : ℕ} (hl : δ.natAbs ∣ l) (x y : N)
    (hxy : (x : V) - y ∈ (l : ℝ) • N) (j : S.J) : S.red j x = S.red j y := by
  obtain ⟨z, hz, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxy
  have hv : x - y = l • (⟨z, hz⟩ : N) := by
    apply Subtype.ext
    rw [Nat.cast_smul_eq_nsmul] at he
    exact he.symm
  have hl' : (l : ZMod (S.r j)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((S.prime_dvd j).trans hl)
  rw [← sub_eq_zero, ← map_sub, hv, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (S.r j)),
    hl', zero_smul]

theorem periodic {l : ℕ} (hl : δ.natAbs ∣ l) (x y : N) (hx : useful D δ.natAbs x)
    (hy : useful D δ.natAbs y) (hxy : (x : V) - y ∈ (l : ℝ) • N) :
    S.sign x = S.sign y := by
  rw [S.sign_of_useful x hx, S.sign_of_useful y hy]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hv : S.red j x (S.torsion y hy j).v ≠ 0 := by
    rw [S.red_periodic hl x y hxy]
    exact (S.torsion y hy j).outside
  rw [S.torsion_sign_eq _ hx j _ hv, S.red_periodic hl x y hxy]
  rfl

/-- An auxiliary vector outside the kernel after scaling also lies outside
the original kernel. This yields the local scalar rule without choosing
compatible vectors for all lattice points. -/
theorem local_scale (d : ℤ) (x : N) (hx : useful D δ.natAbs x)
    (hdx : useful D δ.natAbs (d • x)) (j : S.J) :
    (S.torsion (d • x) hdx j).sign = legendreSym (S.r j) d * (S.torsion x hx j).sign := by
  let v := (S.torsion (d • x) hdx j).v
  have he : S.red j (d • x) = (d : ZMod (S.r j)) • S.red j x := by
    rw [map_zsmul]
    exact (Int.cast_smul_eq_zsmul (ZMod (S.r j)) d (S.red j x)).symm
  have hv' : S.red j (d • x) v ≠ 0 := (S.torsion (d • x) hdx j).outside
  have hv : S.red j x v ≠ 0 := by
    intro h
    exact hv' (by rw [he, LinearMap.smul_apply, h, smul_zero])
  rw [S.torsion_sign_eq _ hdx j v hv', S.torsion_sign_eq _ hx j v hv, he, localSign_scale]
  rfl

/-- The product over all primes in the discriminant is the Kronecker
symbol, with both signs of d and both signs of δ allowed. -/
theorem smul (hN : ZLattice.IsEven N) (hδ : δ ≡ 1 [ZMOD 4]) (hs : Squarefree δ.natAbs)
    (d : ℤ) (hd : IsCoprime d (↑(δ.natAbs * D.M) : ℤ)) (x : N)
    (hx : useful D δ.natAbs x) :
    S.sign (d • x) = TauCeti.kroneckerSym δ d * S.sign x := by
  have hdx := (useful_smul_iff hN (Nat.pos_of_ne_zero hs.ne_zero) hd x).mpr hx
  rw [S.sign_of_useful _ hdx, S.sign_of_useful _ hx,
    ← genus_reciprocity hδ hs S.r S.index S.hr, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => S.local_scale d x hx hdx j

/-- With the full support modulus, the zero extension is periodic too. -/
theorem periodic_all (hN : ZLattice.IsEven N) (hδ : 0 < δ.natAbs) {l : ℕ}
    (hl : δ.natAbs * D.M ∣ l) (x y : N) (hxy : (x : V) - y ∈ (l : ℝ) • N) :
    S.sign x = S.sign y := by
  have he := useful_periodic_iff (D := D) hN hδ hl x y hxy
  by_cases hx : useful D δ.natAbs x
  · exact S.periodic ((dvd_mul_right _ _).trans hl) x y hx (he.mp hx) hxy
  · rw [S.sign_of_not_useful _ hx, S.sign_of_not_useful _ (he.not.mp hx)]

theorem smul_all (hN : ZLattice.IsEven N) (hδ : δ ≡ 1 [ZMOD 4]) (hs : Squarefree δ.natAbs)
    (d : ℤ) (hd : IsCoprime d (↑(δ.natAbs * D.M) : ℤ)) (x : N) :
    S.sign (d • x) = TauCeti.kroneckerSym δ d * S.sign x := by
  by_cases hx : useful D δ.natAbs x
  · exact S.smul hN hδ hs d hd x hx
  · have hn := (useful_smul_iff hN (Nat.pos_of_ne_zero hs.ne_zero) hd x).not.mpr hx
    rw [S.sign_of_not_useful _ hn, S.sign_of_not_useful _ hx, mul_zero]

section Compare

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Identify the same torsion plane across two presentations of its prime. -/
def castTorsion (h : p = q) (A : TorsionData p) : TorsionData q := by
  subst q
  exact A

/-- Agreement of the torsion actions and Weil pairings up to a
degree-one isometry. The auxiliary vectors can be unrelated. -/
def Isometric (A : TorsionData p) (B : TorsionData q) : Prop :=
  ∃ h : p = q, Nonempty (Transport (castTorsion h A) B 1)

theorem Isometric.of_transport {A B : TorsionData p} (f : Transport A B 1) :
    Isometric A B := ⟨rfl, ⟨f⟩⟩

theorem Isometric.same {A B : TorsionData p} (hB : A.B = B.B) (hx : A.x = B.x) :
    Isometric A B := by
  refine Isometric.of_transport
    ⟨LinearEquiv.refl (ZMod p) (Plane p), fun _ => ?_, fun _ _ => ?_⟩
  · simp [hx]
  · simp [hB]

theorem Isometric.sign_eq {A : TorsionData p} {B : TorsionData q}
    (h : Isometric A B) : A.sign = B.sign := by
  obtain ⟨he, ⟨f⟩⟩ := h
  subst q
  change Transport A B 1 at f
  rw [f.target_sign, legendreSym.at_one, one_mul]

end Compare

section Reindex

variable {J' : Type} [Fintype J']

/-- Match the two enumerations by the numerical prime. -/
theorem agrees_by_prime (x : N) (hx : useful D δ.natAbs x)
    (r' : J' → ℕ) [∀ j, Fact (r' j).Prime] (index' : J' ≃ ↥δ.natAbs.primeFactors)
    (hr' : ∀ j, r' j = (index' j).val) (T : ∀ j, TorsionData (r' j))
    (compatible : ∀ j j', S.r j = r' j' → Isometric (S.torsion x hx j) (T j')) :
    S.sign x = ∏ j, (T j).sign := by
  rw [S.sign_of_useful _ hx]
  refine Fintype.prod_equiv (S.index.trans index'.symm) _ _ fun j => ?_
  apply Isometric.sign_eq
  apply compatible
  rw [S.hr, hr', Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Reindexing and symplectic change of coordinates preserve the product.
Only the pairing and the operator enter the compatibility hypothesis. -/
theorem agrees (x : N) (hx : useful D δ.natAbs x)
    (r' : J' → ℕ) [∀ j, Fact (r' j).Prime] (index' : J' ≃ ↥δ.natAbs.primeFactors)
    (hr' : ∀ j, r' j = (index' j).val) (T : ∀ j, TorsionData (r' j))
    (compatible : ∀ j j', S.index j = index' j' → Isometric (S.torsion x hx j) (T j')) :
    S.sign x = ∏ j, (T j).sign := by
  apply S.agrees_by_prime x hx r' index' hr' T
  intro j j' he
  exact compatible j j' (Subtype.ext ((S.hr j).symm.trans (he.trans (hr' j'))))

end Reindex

/-- Match the sign of a useful lattice vector to the geometric shell's
weight with arbitrary auxiliary vectors and enumeration of the primes. -/
theorem agrees_shell {A U : Type} [AddCommGroup A] [CommGroup U] {k : ℕ}
    (x : N) (hx : useful D δ.natAbs x) (W : ShellData.TorsionShell A U k)
    (index' : W.J ≃ ↥δ.natAbs.primeFactors) (hr' : ∀ j, W.r j = (index' j).val)
    (s : W.S) (y : W.X s)
    (compatible : ∀ j j', S.index j = index' j' →
      Isometric (S.torsion x hx j) (W.T s y j')) :
    S.sign x = W.data.ω s y :=
  S.agrees x hx W.r index' hr' (W.T s y) compatible

end SignData

end

#print axioms SignData.torsion_sign_eq
#print axioms SignData.sign_sq
#print axioms SignData.red_periodic
#print axioms SignData.periodic
#print axioms SignData.local_scale
#print axioms SignData.smul
#print axioms SignData.periodic_all
#print axioms SignData.smul_all
#print axioms SignData.Isometric.sign_eq
#print axioms SignData.agrees_by_prime
#print axioms SignData.agrees
#print axioms SignData.agrees_shell

end PrimeTwists
