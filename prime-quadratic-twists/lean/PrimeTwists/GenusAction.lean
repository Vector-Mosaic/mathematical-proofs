module

public import PrimeTwists.Height
public import PrimeTwists.Quadratic
public import PrimeTwists.Tate
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

@[expose] public section

/-!
# Galois action on the genus-character sum

The reciprocity input specifies the permutation of the class points and
the genus sign of the translating class. Reindexing the full class sum
then gives the sign action required for rational twist descent. Every
square in the absolute Galois group fixes the sum.
-/

noncomputable section

namespace PrimeTwists.Tate

open scoped Classical
open WeierstrassCurve.Affine TauCeti

variable {J : Type*} [Group J] [Fintype J]

/-- Translating the class points scales their weighted sum by the
quadratic character of the translating class. The order of the classes
and the choice of reciprocity convention do not enter the formula. -/
theorem genus_translate {A : Type*} [AddCommGroup A] (κ : J →* ℤˣ) (f : J → A) (c : J) :
    (∑ i, (κ i : ℤ) • f (c * i)) = (κ c : ℤ) • ∑ i, (κ i : ℤ) • f i := by
  rw [← Equiv.sum_comp (Equiv.mulLeft c) (fun i => (κ i : ℤ) • f i), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Equiv.mulLeft c i = c * i from rfl, map_mul, Units.val_mul]
  rcases Int.units_eq_one_or (κ c) with h | h <;> simp [h]

variable (B : ShortCurve) {F : Type} [Field F] [NumberField F] [DecidableEq F]

/-- Extension of scalars along a chosen embedding of the field of the
height calculation into the same algebraic closure used for descent. -/
def embedPoint (ι : F →ₐ[ℚ] K) : PrimeTwists.Points B F →+ Points B.model :=
  Point.map (W' := B.model) ι

theorem embedPoint_injective (ι : F →ₐ[ℚ] K) : Function.Injective (embedPoint B ι) :=
  Point.map_injective (W' := B.model) ι

theorem embedPoint_order (ι : F →ₐ[ℚ] K) (Y : PrimeTwists.Points B F) :
    addOrderOf (embedPoint B ι Y) = addOrderOf Y :=
  addOrderOf_injective _ (embedPoint_injective B ι) Y

variable {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)

/-- The CM input is expressed on the individual class points. Both
characters agree on the subgroup fixing the product of the roots. -/
theorem genus_eigen (ι : F →ₐ[ℚ] K) (Y : PrimeTwists.Points B F)
    (degree : J → ℤ) (f : J → Points B.model) (κ : J →* ℤˣ)
    (hsum : ∑ i, kroneckerSym D (degree i) • f i = embedPoint B ι Y)
    (hκ : ∀ i, (κ i : ℤ) = kroneckerSym D (degree i))
    (hrec : ∀ g : GQ, qD.χ g = qd.χ g →
      ∃ c : J, κ c = qD.χ g ∧ ∀ i, act B.model g (f i) = f (c * i)) :
    ∀ g : GQ, qD.χ g = qd.χ g →
      act B.model g (embedPoint B ι Y) = (qd.χ g : ℤ) • embedPoint B ι Y := by
  intro g hg
  obtain ⟨c, hc, hshift⟩ := hrec g hg
  rw [← hsum, ← hg, ← hc, map_sum]
  simp_rw [← hκ, map_zsmul, hshift]
  exact genus_translate κ f c

/-- Every square fixes the genus sum because both quadratic characters
are trivial on squares. -/
theorem genus_fixed_sq (W : Points B.model)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g → act B.model g W = (qd.χ g : ℤ) • W)
    (g : GQ) : act B.model (g ^ 2) W = W := by
  have hs (χ : GQ →* ℤˣ) : χ (g ^ 2) = 1 := by
    rw [map_pow]
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
  rw [hY _ ((hs qD.χ).trans (hs qd.χ).symm), hs, Units.val_one, one_zsmul]

#print axioms genus_translate
#print axioms embedPoint
#print axioms embedPoint_injective
#print axioms embedPoint_order
#print axioms genus_eigen
#print axioms genus_fixed_sq

end PrimeTwists.Tate
