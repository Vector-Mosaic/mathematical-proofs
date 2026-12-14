import ClassSum
import PrimeTwists.RankinHeight

/-!
# One height criterion on the ordinary genus sum

The same character occurs in the ideal Dirichlet series and in the
weighted point. The input asks only whether the derivative vanishes.
An arbitrary field presentation of the point is not an argument of
that input. A scalar in HeightIdentity can depend on the presentation.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors WeierstrassCurve
open TauCeti Rankin

variable {B : ShortCurve} {D d : ℤ} {X : Images}

namespace Sheet
variable (S : Sheet B D d) (R : Reps B S.F)

def genus : S.F.Pic →* ℤˣ :=
  (S.reps (choose_reps B S.F 1 one_ne_zero).choose).character

theorem genus_apply (I : S.F.A) (hc : (Ideal.absNorm I.val).Coprime D.natAbs) :
    (S.genus (ClassGroup.mk0 I) : ℤ) = kroneckerSym D (Ideal.absNorm I.val) := by
  let R₀ := (choose_reps B S.F 1 one_ne_zero).choose
  change ((S.reps R₀).onIdeal I : ℤ) = _
  exact ((S.reps R₀).onIdeal_good I hc).trans
    (normSign_of_coprime D d (Ideal.absNorm_ne_zero_of_nonZeroDivisors I) hc)

theorem genus_eq : S.genus = (S.reps R).character := by
  ext i
  rw [(S.reps R).character_apply]
  have h := S.genus_apply (R.I i) (S.good R i).1
  rw [R.cls] at h
  exact h

def value (X : Images) : Tate.Points B.model :=
  ∑ i, (S.genus i : ℤ) • S.points X i

theorem value_eq (X : Images) : S.value X = S.total R X := by
  unfold value total
  rw [S.genus_eq R]
  exact Finset.sum_congr rfl fun i _ => by rw [(S.reps R).character_apply]

theorem reverse_value (hb : 2 < d.natAbs) (X : Images) :
    (S.reverse hb).value X = S.value X := by
  obtain ⟨R, _⟩ := choose_reps B S.F 1 one_ne_zero
  exact ((S.reverse hb).value_eq R X).trans ((S.total_swap R X hb).trans (S.value_eq R X).symm)

/-- Weighted count of integral ideals of a specified norm. -/
def count (n : ℕ) : ℤ :=
  ∑ I ∈ normFiber S.F.K n, (S.genus (ClassGroup.mk0 I) : ℤ)

theorem count_eq (n : ℕ) : S.count n = (S.reps R).idealSum n := by
  unfold count
  rw [S.genus_eq R]
  rfl

def coeff : ArithmeticFunction ℤ :=
  squareCorr (correction (conductor B) D d) *
    ⟨fun n => B.model.LFunction n * S.count n, by simp⟩

theorem coeff_eq (a : ArtinAt B X) (Z : Realization X S R) :
    S.coeff = byIdeals (Z.toClass a) (conductor B) := by
  have h : S.count = (S.reps R).idealSum := funext (S.count_eq R)
  unfold coeff
  simp only [h]
  rfl

end Sheet

/-- The classical derivative criterion for the class images of a
single modular parametrization at the specified level. -/
def HeightLaw (X : Images) : Prop :=
  ∀ B D d (S : Sheet B D d) (f : ℂ → ℂ), Series S.coeff f →
    (addOrderOf (S.value X) = 0 ↔ deriv f 1 ≠ 0)

theorem height (h : HeightLaw X) :
    Rankin.HeightFormula conductor (collection X) := by
  rintro B D d _ Y ⟨S, R, Z, a, rfl⟩ _ _ _ f hf
  rw [← S.coeff_eq R a Z] at hf
  have hw := h B D d S f hf
  rw [S.value_eq R X, Z.h, Tate.embedPoint_order] at hw
  exact (height_identity_iff Z.Y _).mpr hw

#print axioms Sheet.genus_apply
#print axioms Sheet.reverse_value
#print axioms Sheet.coeff_eq
#print axioms height
end PrimeTwists.Canonical
