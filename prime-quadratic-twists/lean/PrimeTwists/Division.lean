module

public import PrimeTwists.Homothety
public import PrimeTwists.TateMixing
public import PrimeTwists.Sah
public import PrimeTwists.TranslationBounds
public import PrimeTwists.SeedDetection
public import PrimeTwists.Cyclotomic

@[expose] public section

/-!
# An unconditional division bound and inert reduction theorem

For the two-primary division fields used here, the input patterned on
Lombardo and Tronto follows from a short-curve isogeny obstruction and
a compact matrix argument.  Neither open image nor a general theorem
on heights in a torsion field is required.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve

theorem Tate.scalar (E : ShortCurve) :
    ∃ g : GQ, ∃ u : ℤ_[2], u ≠ 1 ∧ ρ E.model g = u • (1:Kummer.Mat) := by
  apply Kummer.homothety (ρ E.model) (continuous_ρ _) (mixing E)
    (conjugation embedding) (conjugation_squared _) (determinant E.model 0 _) (frob 3)
  intro m hm
  rw [det_ρ]
  change cyclotomicTwo (frob 3) ^ m ≠ 1
  rw [cyclotomicTwo_frob 3 (by decide) (by decide)]
  norm_cast
  exact ne_of_gt (Nat.one_lt_pow hm.ne' (by decide))

theorem Tate.division (E : ShortCurve) (P : E.model.toAffine.Point) (hP : addOrderOf P = 0) :
    LombardoTronto E.model P := by
  have ht := exists_translation E P hP (scalar E)
  obtain ⟨b,hb⟩ := (tower E.model P).action.bound_of_mixing (mixing E) ht
  refine ⟨Nat.factorial b, Nat.factorial_ne_zero _, fun j => ?_⟩
  rw [← index_eq_degree_quotient]
  exact Nat.dvd_factorial AddSubgroup.index_pos (hb j)

theorem divisionInput : DivisionInput := fun E _ => Tate.division E

/-- Unconditional detection for an arbitrary point transforming by
the genus character over the imaginary quadratic field. -/
theorem genus_detection {B : ShortCurve} {d e : ℤ}
    (qD : QuadraticAction d) (qd : QuadraticAction e)
    (Y : Tate.Points B.model) (hd : d * e < 0)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g →
      Tate.act B.model g Y = (qd.χ g : ℤ) • Y)
    (hn : addOrderOf Y = 0) (u : ℕ) :
    ChebotarevClass (Detects B Y (qD.χ * qd.χ) u) :=
  seed_detection qD qd Y divisionInput hd hY hn u

#print axioms Tate.scalar
#print axioms Tate.division
#print axioms divisionInput
#print axioms genus_detection
end PrimeTwists
