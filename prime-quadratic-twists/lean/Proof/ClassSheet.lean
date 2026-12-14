import PrimeComponent
import LevelExistence
import IdealRepresentatives
import CyclicLevel

/-!
# A single class group for the height and specialization calculations

A sheet fixes the field (with its integral generator) and the level
quotient. Neither the splitting of the discriminant into genus factors
nor the choice of integral representatives is an argument to Images.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors

abbrev Domain.c (F : Domain) := (1 - NumberField.discr F.K) / 4
abbrev Domain.Pic (F : Domain) := ClassGroup (𝓞 F.K)
abbrev Domain.A (F : Domain) := (Ideal (𝓞 F.K))⁰

theorem conductor_ne (B : ShortCurve) : conductor B ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr (WeierstrassCurve.algorithmicConductor_ne_bot ℤ B.model)

structure SheetAt (n : ℕ) (D d : ℤ) where
  h : HeegnerPair n D d
  F : Domain
  disc : NumberField.discr F.K = D*d
  l : Level.Values n
  hl : Level.Satisfies n F.c l

abbrev Sheet (B : ShortCurve) := SheetAt (conductor B)

variable {B : ShortCurve} {D d : ℤ}

theorem exists_sheet (h : HeegnerPair (conductor B) D d) : Nonempty (Sheet B D d) := by
  obtain ⟨F, hf⟩ := pair_field h
  obtain ⟨l, hl⟩ := level_exists h
  exact ⟨h, F, hf, l, by rwa [Domain.c, hf]⟩

namespace Sheet
variable (S : Sheet B D d)

def reverse (hb : 2 < d.natAbs) : Sheet B d D :=
  ⟨Varying.reverse_pair S.h hb, S.F, S.disc.trans (mul_comm D d), S.l, S.hl⟩

def quotient : 𝓞 S.F.K →ₐ[ℤ] ZMod (conductor B) :=
  (level_map (conductor_ne B) _ S.l S.hl).choose.comp S.F.order.toAlgHom

theorem onto : Function.Surjective S.quotient :=
  (level_map (conductor_ne B) _ S.l S.hl).choose_spec.1.comp S.F.order.surjective

theorem quotient_value (i : Level.Slot (conductor B)) :
    ((S.quotient (S.F.order.symm QuadraticAlgebra.omega)).val :
      ZMod (Level.modulus (conductor B) i)) = S.l i := by
  rw [quotient, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  exact (level_map (conductor_ne B) _ S.l S.hl).choose_spec.2 i

end Sheet

/-- The unweighted images of individual CM pairs on one rational curve. -/
abbrev Images := ∀ (B : ShortCurve) (F : Domain),
  (𝓞 F.K →ₐ[ℤ] ZMod (conductor B)) → F.Pic → Tate.Points B.model

def Sheet.points (S : Sheet B D d) (X : Images) : S.F.Pic → Tate.Points B.model :=
  X B S.F S.quotient

theorem reverse_points (S : Sheet B D d) (X : Images) (hb : 2 < d.natAbs) :
    (S.reverse hb).points X = S.points X := rfl

/-- A simultaneous choice of integral ideals. The modulus does not
depend on which factor of the discriminant is called fixed. -/
structure Reps (B : ShortCurve) (F : Domain) where
  I : F.Pic → F.A
  unit : I 1 = 1
  cls : ∀ i, ClassGroup.mk0 (I i) = i
  good : ∀ i, (Ideal.absNorm (I i).val).Coprime
    ((NumberField.discr F.K).natAbs * (2 * conductor B))

variable {F : Domain}
def Reps.norm (R : Reps B F) (i : F.Pic) := Ideal.absNorm (R.I i).val
def Reps.deg (R : Reps B F) (i : F.Pic) : ℤ := R.norm i

theorem Reps.one (R : Reps B F) : R.norm 1 = 1 := by
  simp [norm, R.unit]

theorem choose_reps (B : ShortCurve) (F : Domain) (t : ℕ) (ht : t ≠ 0) :
    ∃ R : Reps B F, ∀ i, (R.norm i).Coprime t := by
  have hn : (NumberField.discr F.K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F.K)
  obtain ⟨I, hu, hi⟩ := choose_ideals F.K _
    (mul_ne_zero (mul_ne_zero hn (mul_ne_zero (by decide : (2:ℕ) ≠ 0) (conductor_ne B))) ht)
  exact ⟨⟨I, hu, fun i => (hi i).1, fun i => (Nat.coprime_mul_iff_right.mp (hi i).2).1⟩,
    fun i => (Nat.coprime_mul_iff_right.mp (hi i).2).2⟩

namespace Sheet
variable (S : Sheet B D d) (R : Reps B S.F)

theorem good (i : S.F.Pic) : (R.norm i).Coprime D.natAbs ∧ (R.norm i).Coprime d.natAbs := by
  have h := (Nat.coprime_mul_iff_right.mp (R.good i)).1
  rw [S.disc, Int.natAbs_mul, Nat.coprime_mul_iff_right] at h
  exact h

def reps : CM.Representatives D d S.F.Pic R.deg where
  K := S.F.K
  dim := S.F.dim
  discr := S.disc
  imag := lt_trans S.h.imag (by decide)
  modD := S.h.modD
  modd := S.h.modd
  classes := MulEquiv.refl _
  rep := R.I
  mk_rep := R.cls
  norm := fun _ => rfl
  good := fun i => by simpa [Reps.deg, Int.gcd] using ((S.good R i).1.symm).gcd_eq_one
  goodd := fun i => by simpa [Reps.deg, Int.gcd] using ((S.good R i).2.symm).gcd_eq_one

theorem reverse_reps (hb : 2 < d.natAbs) :
    (S.reverse hb).reps R = (S.reps R).swap := rfl

end Sheet
#print axioms exists_sheet
#print axioms Sheet.quotient_value
#print axioms choose_reps
#print axioms Sheet.reverse_reps
end PrimeTwists.Canonical
