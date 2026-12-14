import HPeriodsDirections
import HPeriodsKernel

/-!
# The marked quotients of the standard complex torus

On the first quotient the scalar is p and the new period is pτ.
On each remaining quotient the scalar is 1 and the added period is (τ+i)/p.
The explicit kernel descriptions give degree p in both cases.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Complex UpperHalfPlane TauCeti Isogeny
open scoped Classical UpperHalfPlane WeierstrassCurve

private theorem standard_mem (τ : ℍ) (z : ℂ) :
    z ∈ τ.periodPair.lattice ↔ ∃ a b : ℤ, (a : ℂ)*(τ : ℂ) + b = z := by
  rw [PeriodPair.mem_lattice]
  change (∃ a b : ℤ, (a : ℂ)*(τ : ℂ) + (b : ℂ)*1 = z) ↔ _
  simp only [mul_one]

theorem period_up (p : ℕ) [Fact p.Prime] (τ : ℍ) (n : ℕ) :
    ∃ e : Isogeny τ.periodPair.ellipticLatticeModel.toAffine
      (up p τ).periodPair.ellipticLatticeModel.toAffine,
      e.degree = p ∧ e.toPointHom (periodPoints p τ 0) = 0 ∧
      e.toPointHom (τ.periodPair.weierstrassPoint (1 / (n : ℂ))) =
        p • (up p τ).periodPair.weierstrassPoint (1 / (n : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let u := Units.mk0 (p : ℂ) hp
  have hu : ∀ z ∈ τ.periodPair.lattice, (u : ℂ) * z ∈ (up p τ).periodPair.lattice := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := (standard_mem _ _).mp hz
    refine (standard_mem _ _).mpr ⟨a, (p : ℤ) * b, ?_⟩
    change (a : ℂ) * ((p : ℂ) * τ) + (((p : ℤ) * b : ℤ) : ℂ) =
      (p : ℂ) * ((a : ℂ) * τ + b)
    push_cast
    ring
  have ht : (u : ℂ) * (1 / (p : ℂ)) ∈ (up p τ).periodPair.lattice := by
    change (p : ℂ) * (1 / (p : ℂ)) ∈ _
    rw [mul_div_cancel₀ _ hp]
    exact (up p τ).periodPair.ω₂_mem_lattice
  have hk : ∀ z : ℂ, (u : ℂ) * z ∈ (up p τ).periodPair.lattice →
      ∃ k : ℤ, z - k * (1 / (p : ℂ)) ∈ τ.periodPair.lattice := by
    intro z hz
    obtain ⟨a,b,h⟩ := (standard_mem _ _).mp hz
    change (a : ℂ) * ((p : ℂ) * τ) + b = (p : ℂ) * z at h
    refine ⟨b, (standard_mem _ _).mpr ⟨a, 0, ?_⟩⟩
    rw [Int.cast_zero, add_zero]
    apply mul_left_cancel₀ hp
    rw [mul_sub, ← h]
    field_simp
    ring
  obtain ⟨e, hd, hz, he⟩ := cyclic_period_hom τ.periodPair (up p τ).periodPair u
    (1 / (p : ℂ)) hu ht hk
  rw [← periodPoints_zero] at hd hz
  refine ⟨e, hd.trans ((period_directions p τ).1 0), hz, ?_⟩
  rw [he, PeriodPair.nsmul_weierstrassPoint]
  rfl

theorem period_down (p : ℕ) [Fact p.Prime] (i : Fin p) (τ : ℍ) (n : ℕ) :
    ∃ e : Isogeny τ.periodPair.ellipticLatticeModel.toAffine
      (down p i τ).periodPair.ellipticLatticeModel.toAffine,
      e.degree = p ∧ e.toPointHom (periodPoints p τ i.succ) = 0 ∧
      e.toPointHom (τ.periodPair.weierstrassPoint (1 / (n : ℂ))) =
        (down p i τ).periodPair.weierstrassPoint (1 / (n : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let t := ((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)
  have hu : ∀ z ∈ τ.periodPair.lattice, (1 : ℂ) * z ∈ (down p i τ).periodPair.lattice := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := (standard_mem _ _).mp hz
    refine (standard_mem _ _).mpr ⟨a * p, b - a * i.val, ?_⟩
    change (((a * p : ℤ) : ℂ) * t + ((b - a * i.val : ℤ) : ℂ)) =
      1 * ((a : ℂ) * τ + b)
    unfold t
    push_cast
    field_simp
    ring
  have ht : (1 : ℂ) * t ∈ (down p i τ).periodPair.lattice := by
    rw [one_mul]
    exact (down p i τ).periodPair.ω₁_mem_lattice
  have hk : ∀ z : ℂ, (1 : ℂ) * z ∈ (down p i τ).periodPair.lattice →
      ∃ k : ℤ, z - k * t ∈ τ.periodPair.lattice := by
    intro z hz
    rw [one_mul] at hz
    obtain ⟨a,b,rfl⟩ := (standard_mem _ _).mp hz
    refine ⟨a, (standard_mem _ _).mpr ⟨0, b, ?_⟩⟩
    change (0 : ℤ) * (τ : ℂ) + (b : ℂ) = (a : ℂ) * t + b - a * t
    rw [Int.cast_zero, zero_mul, zero_add, add_sub_cancel_left]
  obtain ⟨e, hd, hz, he⟩ := cyclic_period_hom τ.periodPair (down p i τ).periodPair 1 t hu ht hk
  unfold t at hd hz
  rw [← periodPoints_succ] at hd hz
  refine ⟨e, hd.trans ((period_directions p τ).1 i.succ), hz, ?_⟩
  rw [he, Units.val_one, one_mul]

#print axioms period_up
#print axioms period_down

end PrimeTwists.Hecke
