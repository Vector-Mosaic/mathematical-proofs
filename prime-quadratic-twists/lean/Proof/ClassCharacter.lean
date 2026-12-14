import ClassHeight
import SplitReduction

/-!
# A height criterion with no discriminant factorization as input

The analytic hypothesis takes a nontrivial quadratic character of the
ordinary ideal class group. It refers to neither that character's
expression as a product of Dirichlet characters nor the lattice or
group of the reduction argument. We check the specialization to our
genus characters here.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors WeierstrassCurve
open Rankin TauCeti
variable {B : ShortCurve} {F : Domain} {D d : ℤ} {X : Images}

theorem quotient_onto {n : ℕ} (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (hn : n ≠ 0) :
    Function.Surjective q := by
  let _ : NeZero n := ⟨hn⟩
  intro x
  exact ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem genus_nontrivial (S : Sheet B D d) (a : ArtinAt B X) : S.genus ≠ 1 := by
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  obtain ⟨g,hg,hg'⟩ := Z.qD.exists_both_neg Z.qd (Int.squarefree_natAbs.mpr S.h.fixed)
    (Int.squarefree_natAbs.mpr S.h.varying) ((by decide : 1 < 2).trans S.h.big) S.h.other
  obtain ⟨i,hi,_⟩ := (Z.toClass a).hrec g (hg.trans hg'.symm)
  have hn : S.genus i = -1 := (DFunLike.congr_fun (S.genus_eq R) i).trans (hi.trans hg)
  intro h
  rw [h] at hn
  exact (by decide : (1 : ℤˣ) ≠ -1) hn

def classCount (χ : F.Pic →* ℤˣ) (n : ℕ) : ℤ :=
  ∑ I ∈ normFiber F.K n, (χ (ClassGroup.mk0 I) : ℤ)

def classCorrection (N : ℕ) (F : Domain) (p : ℕ) : ℤ :=
  (if p ∣ N then (0 : ℤ) else (p : ℤ)) * kroneckerSym (NumberField.discr F.K) p

def rankin (B : ShortCurve) (χ : F.Pic →* ℤˣ) : ArithmeticFunction ℤ :=
  squareCorr (classCorrection (conductor B) F) *
    ⟨fun n => B.model.LFunction n * classCount χ n, by simp⟩

theorem rankin_eq (S : Sheet B D d) : rankin B S.genus = S.coeff := by
  have hc : classCorrection (conductor B) S.F = correction (conductor B) D d := by
    ext p
    rw [classCorrection, correction, S.disc,
      kroneckerSym_mul_left_of_ne_neg_one (by omega : (p : ℤ) ≠ -1), mul_assoc]
  unfold rankin
  rw [hc]
  rfl

/-- The classical Gross–Zagier criterion at conductor one over the CM
field, in terms of the full finite Rankin series. -/
def DerivativeLaw (X : Images) : Prop :=
  ∀ (B : ShortCurve) (F : Domain), SplitField (conductor B) F →
    ∀ (q : 𝓞 F.K →ₐ[ℤ] ZMod (conductor B)) (χ : F.Pic →* ℤˣ), χ ≠ 1 →
      ∀ f, Series (rankin B χ) f →
        (addOrderOf (∑ i, (χ i : ℤ) • X B F q i) = 0 ↔ deriv f 1 ≠ 0)

theorem height_of_derivative (a : Artin X) (h : DerivativeLaw X) : HeightLaw X := by
  intro B D d S f hf
  have hs : SplitField (conductor B) S.F := by
    rw [SplitField, S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  exact h B S.F hs S.quotient S.genus (genus_nontrivial S (a B)) f (by rwa [rankin_eq])

#print axioms genus_nontrivial
#print axioms rankin_eq
#print axioms height_of_derivative
end PrimeTwists.Canonical
