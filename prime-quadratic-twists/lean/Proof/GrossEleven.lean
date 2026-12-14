import RealSeventeen
import Imaginary23
import LevelEleven
import CommonImages

/-!
# A level-eleven genus sum for the factorization −391 = (−23) · 17

For images of CM points under a map from the Jacobian of X₀(11) to B,
we isolate two geometric inputs. The arithmetic tests for Gross's criterion
and the action of complex conjugation on the weighted sum are proved below.
The hypothesis on the conductor is supplied separately.
-/

noncomputable section
namespace PrimeTwists.Eleven
open Canonical
open scoped Classical NumberField WeierstrassCurve

/-- The specialization of Gross (1984), §15, Proposition 15.1, after mapping
to B. This input concerns infinite order of the ordinary genus sum. It
includes neither the class-number calculations nor a projection formula. -/
def GrossTest (B : ShortCurve) (X : Images) : Prop :=
  ∀ (S : Sheet B (-23) 17) (I : S.F.A), I.val = RingHom.ker S.quotient.toRingHom →
    Ideal.absNorm I.val = 11 → S.genus (ClassGroup.mk0 I) = -1 →
    ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'],
    Module.finrank ℚ K = 2 → NumberField.discr K = 17 →
    Module.finrank ℚ K' = 2 → NumberField.discr K' = -23 →
    5 ∣ (11 - 1) / Nat.gcd (11 - 1) 12 →
    ¬ 5 ∣ NumberField.classNumber K * NumberField.classNumber K' →
    addOrderOf (S.value X) = 0

/-- The action on individual class images from the Fricke involution
(Gross, §§4–5), using the indexing by ℂ/𝔞. The translation may depend on
the sheet, but it is the same for every ideal class of that sheet. -/
def Fricke (B : ShortCurve) (X : Images) : Prop :=
  ∀ (S : Sheet B (-23) 17) (I : S.F.A), I.val = RingHom.ker S.quotient.toRingHom →
    Ideal.absNorm I.val = 11 → ∃ T : Tate.Points B.model, ∀ i : S.F.Pic,
      Tate.act B.model cc (S.points X i) = T - S.points X (ClassGroup.mk0 I * i⁻¹)

variable {B : ShortCurve} {X : Images}

/-- Discharge both class-number conditions and the level calculation. -/
theorem value_order (hB : conductor B = 11) (gross : GrossTest B X)
    (S : Sheet B (-23) 17) : addOrderOf (S.value X) = 0 := by
  obtain ⟨I, he, hn, hg⟩ := level_genus S hB
  obtain ⟨K, _, _, hK, hd, hc⟩ := real17
  obtain ⟨K', _, _, hK', hd', hc'⟩ := imag23
  apply gross S I he hn hg K K' hK hd hK' hd' (by decide)
  exact fun h => ((by decide : Nat.Prime 5).dvd_mul.mp h).elim hc hc'

/-- The unprojected seed needs only the criterion on the Jacobian images. -/
theorem example_value (hB : conductor B = 11) (gross : GrossTest B X) :
    ∃ S : Sheet B (-23) 17, addOrderOf (S.value X) = 0 := by
  obtain ⟨S⟩ := exists_sheet (B := B) (D := -23) (d := 17) (by rw [hB]; exact pair)
  exact ⟨S, value_order hB gross S⟩

section Character

variable {J : Type*} [Group J] [Fintype J] (χ : J →* ℤˣ) (j : J)

private theorem character_sum_zero (hj : χ j = -1) :
    (∑ i, (χ i : ℤ)) = 0 := by
  have h : (∑ i, (χ (j * i) : ℤ)) = ∑ i, (χ i : ℤ) :=
    Equiv.sum_comp (Equiv.mulLeft j) (fun i => (χ i : ℤ))
  simp only [map_mul, hj, Units.val_neg, neg_one_mul,
    Finset.sum_neg_distrib] at h
  omega

private theorem reflected_sum {A : Type*} [AddCommGroup A] (f : J → A) (hj : χ j = -1) :
    (∑ i, (χ i : ℤ) • f (j * i⁻¹)) = -(∑ i, (χ i : ℤ) • f i) := by
  calc
    _ = ∑ i, (χ i : ℤ) • f (j * i) := by
      refine Fintype.sum_equiv (Equiv.inv J) _ _ fun i => ?_
      change (χ i : ℤ) • f (j * i⁻¹) = (χ i⁻¹ : ℤ) • f (j * i⁻¹)
      rw [map_inv]
      rcases Int.units_eq_one_or (χ i) with h | h <;> simp [h]
    _ = _ := by rw [Tate.genus_translate, hj]; simp

end Character

/-- Translation cancels in the weighted sum. The minus sign of the
Fricke involution cancels the genus sign of the level ideal. -/
theorem value_fixed (hB : conductor B = 11) (fricke : Fricke B X)
    (S : Sheet B (-23) 17) : Tate.act B.model cc (S.value X) = S.value X := by
  obtain ⟨I, he, hn, hg⟩ := level_genus S hB
  obtain ⟨T, hT⟩ := fricke S I he hn
  unfold Sheet.value
  rw [map_sum]
  simp_rw [map_zsmul, hT, zsmul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, character_sum_zero S.genus _ hg,
    zero_smul, zero_sub, reflected_sum S.genus _ (S.points X) hg, neg_neg]

theorem project_eq_two (hB : conductor B = 11) (fricke : Fricke B X)
    (S : Sheet B (-23) 17) : S.project X = (2 : ℕ) • S.value X := by
  rw [Sheet.project, value_fixed hB fricke S, show (-23 : ℤ).sign = -1 by decide,
    neg_one_zsmul, sub_neg_eq_add, two_nsmul]

/-- The same sheet gives an infinite-order point and an infinite-order
projection to the varying component. -/
theorem example_seed (hB : conductor B = 11) (gross : GrossTest B X) (fricke : Fricke B X) :
    ∃ S : Sheet B (-23) 17, addOrderOf (S.value X) = 0 ∧ addOrderOf (S.project X) = 0 := by
  obtain ⟨S, hs⟩ := example_value hB gross
  refine ⟨S, hs, ?_⟩
  rw [project_eq_two hB fricke S, addOrderOf_nsmul' (S.value X) two_ne_zero, hs, Nat.zero_div]

#print axioms value_order
#print axioms example_value
#print axioms value_fixed
#print axioms project_eq_two
#print axioms example_seed
end PrimeTwists.Eleven
