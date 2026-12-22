import SieveResidueMain
import MaskShapes
import GlueExceptional
import GeometricSieveShort

/-! # Short-prime tests on the integral orbits in a mask

A selected orbit has a main-body representative and fails one of the two
local tests. The failure persists under all integral translates, including
the shears used to recover the dyadic volume estimate.
-/

noncomputable section
open Finset
open scoped Classical
namespace TwoMarked.Mask
open Orbit Glue RealCount Comparison

variable {q P p : ℕ} {F : Finset Label} {C : ℝ}

def selected (q P : ℕ) (F : Finset Label) (B : Item → Mat ℤ) (p : ℕ) : Finset Item :=
  (group q P F).filter fun a =>
    coef (B a) ∅ ≠ 0 ∧ (exceptional a.2 p ∨ p^2 ∣ (model a.1).Δ.natAbs)

/-- The average counts pairs of a label and an integral orbit.
The underlying denominator still counts labels. -/
theorem residueMean_eq (base : ℕ → Finset Label) (q : ℕ) (P : ℕ → ℕ)
    (B : ℕ → ℕ → Item → Mat ℤ) (k N p : ℕ) :
    residueMean base (windows q P) (fun i n => mainBody (B i n)) k N p =
      ((selected q (P k) (base N) (B k N) p).card:ℝ) / (base N).card := by
  unfold residueMean avg selected
  rw [← sum_boole,group,sum_sigma]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun o _ => ?_
  change (if exceptional o p ∨ p^2 ∣ (model x).Δ.natAbs then
    mainBody (B k N) x o else (0:ℝ)) = _
  simp only [mainBody]
  split_ifs <;> tauto

def localRows (p : ℕ) [NeZero p] : Finset (Mat (ZMod (p^2))) :=
  univ.filter fun A => SingularFlags.delta A = 0 ∨
    GeometricSieve.Exceptional ((GeometricSieve.red p).mapMatrix A)

private theorem reduce_twice (p : ℕ) (A : Mat ℤ) :
    (GeometricSieve.red p).mapMatrix ((Int.castRingHom (ZMod (p^2))).mapMatrix A) =
      (Int.castRingHom (ZMod p)).mapMatrix A := by
  ext
  simp [RingHom.mapMatrix_apply]

/-- Both tests apply without any choice of integral representative. -/
theorem mem_localRows [Fact p.Prime] {x : Label} {o : IntegralOrbit} {A : Mat ℤ}
    (ho : o ∈ (W q P x).raw) (he : integralOrbit A = o)
    (h : exceptional o p ∨ p^2 ∣ (model x).Δ.natAbs) :
    (Int.castRingHom (ZMod (p^2))).mapMatrix A ∈ localRows p := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases h with h | h
  · right
    rw [reduce_twice]
    exact (exceptional_iff he p).mp h
  · left
    rw [← SingularFlags.map_delta]
    change ((Glue.D A : ℤ) : ZMod (p^2)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, int_disc (passes ho he).label]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h) _

/-- This bound is uniform in the height, cylinder and sieve mask. -/
theorem localRows_bound : ∃ c : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    ((localRows p).image coef).card ≤ c*p^30 := by
  obtain ⟨c,hc⟩ := GeometricSieve.short_card
  exact ⟨c, fun p _ => card_image_le.trans (hc p (Fact.out : p.Prime) _
    (fun _ h => (mem_filter.mp h).2))⟩

/-- Orbit counting sees the local density plus the boundary loss. -/
theorem Shapes.selected_upper (s : Shapes q P F C) (p : ℕ) [Fact p.Prime] :
    ((selected q P F s.B p).card:ℝ) ≤
      ((((localRows p).image coef).card:ℝ) / ((p^2:ℕ):ℝ)^16 + ((p^2:ℕ):ℝ) / (16*C)) *
        (3^16 * (16*C)^16) * 16 := by
  have hi : selected q P F s.B p ⊆ group q P F := filter_subset _ _
  apply (s.family.restrict hi).main_upper (fun _ ha => (mem_filter.mp ha).2.1)
  intro a ha g
  have he : integralOrbit (g • s.B a) = a.2 :=
    (integralOrbit_eq.mpr ⟨project g,rfl⟩).trans (s.rep a (hi ha))
  exact mem_image.mpr ⟨_, mem_localRows (mem_group.mp (hi ha)).2 he (mem_filter.mp ha).2.2, rfl⟩

end TwoMarked.Mask
