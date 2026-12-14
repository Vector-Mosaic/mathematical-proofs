import ECBase
import ECSpan
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rank four from noncommuting endomorphisms

Over the r-adic field, the commutator criterion supplies a basis of the
matrix algebra. Integral traces then embed the entire endomorphism ring
in ℤ⁴, even if the four chosen elements generate a proper sublattice.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Matrix Module
open scoped Classical WeierstrassCurve

variable {F : Type} [Field F] [DecidableEq F]
  {W : WeierstrassCurve F} [W.IsElliptic] {r : ℕ} [Fact r.Prime] {e : Frame W r}

/-- Integral trace coordinates give an upper bound on rank. The original
four elements give the matching lower bound by restriction of scalars. -/
private theorem basis_of_traces {K R : Type} [Field K] [CharZero K] [Ring R]
    (ρ : R →+* Matrix (Fin 2) (Fin 2) K) (hρ : Function.Injective ρ)
    (t : R → ℤ) (ht : ∀ z, (ρ z).trace = (t z : K)) (u : Fin 4 → R)
    (b : Basis (Fin 4) K (Matrix (Fin 2) (Fin 2) K)) (hb : ∀ i, ρ (u i) = b i) :
    Nonempty (Basis (Fin 4) ℤ R) := by
  have hadd (x y : R) : t (x + y) = t x + t y := by
    apply Int.cast_injective (α := K)
    rw [Int.cast_add, ← ht, ← ht, ← ht, map_add, trace_add]
  let g : R →ₗ[ℤ] (Fin 4 → ℤ) :=
    (AddMonoidHom.mk' (fun z : R => fun i => t (u i * z)) (by
      intro x y
      funext i
      exact (congrArg t (mul_add (u i) x y)).trans (hadd _ _))).toIntLinearMap
  have hpair (z : R) (i : Fin 4) : (b i * ρ z).trace = (g z i : K) := by
    rw [← hb, ← map_mul, ht]
    rfl
  have hg : Function.Injective g := by
    intro z w h
    apply hρ
    apply Matrix.ext_iff_trace_mul_left.mpr
    let tr := traceLinearMap (Fin 2) K K
    have hf : tr.comp (LinearMap.mulRight K (ρ z)) = tr.comp (LinearMap.mulRight K (ρ w)) := by
      apply b.ext
      intro i
      change (b i * ρ z).trace = (b i * ρ w).trace
      rw [hpair, hpair, h]
    intro A
    exact DFunLike.congr_fun hf A
  have hu : LinearIndependent ℤ u := by
    apply LinearIndependent.of_comp ρ.toAddMonoidHom.toIntLinearMap
    change LinearIndependent ℤ (ρ ∘ u)
    rw [show ρ ∘ u = ⇑b from funext hb]
    exact b.linearIndependent.restrict_scalars' ℤ
  have : Module.Finite ℤ R := Module.Finite.of_injective g hg
  have : Module.Free ℤ R := Module.Free.of_equiv (LinearEquiv.ofInjective g hg).symm
  refine ⟨finBasisOfFinrankEq ℤ R (le_antisymm ?_ ?_)⟩
  · simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hg
  · simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank

/-- The r-adic representation is faithful since its determinant is the degree. -/
def liftRep (M : Matrices W e) :
    Endo W →+* Matrix (Fin 2) (Fin 2) ℚ_[r] :=
  (algebraMap ℤ_[r] ℚ_[r]).mapMatrix.comp M.rep

theorem liftRep_det (M : Matrices W e) (z : Endo W) :
    (liftRep M z).det = (z.degree : ℚ_[r]) := by
  rw [liftRep, RingHom.comp_apply, ← RingHom.map_det, M.det, map_natCast]

private theorem liftRep_det_ne_zero (M : Matrices W e) {z : Endo W} (hz : z ≠ 0) :
    (liftRep M z).det ≠ 0 := by
  rw [liftRep_det, Nat.cast_ne_zero]
  exact (Isogeny.Hom.degree_eq_zero_iff z).not.mpr hz

private theorem liftRep_injective (M : Matrices W e) : Function.Injective (liftRep M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra h
  apply liftRep_det_ne_zero M h
  rw [hz, det_zero]

def intTrace (z : Endo W) : ℤ := 1 + (z.degree : ℤ) - ((1 - z).degree : ℤ)

theorem liftRep_trace (M : Matrices W e) (z : Endo W) :
    (liftRep M z).trace = (intTrace z : ℚ_[r]) := by
  rw [intTrace, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_natCast,
    ← liftRep_det M, ← liftRep_det M, map_sub, map_one]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- Noncommuting endomorphisms force the full endomorphism ring to
be free of rank four over the integers. -/
theorem four_basis (M : Matrices W e) {x y : Endo W} (hne : x * y ≠ y * x) :
    Nonempty (Basis (Fin 4) ℤ (Endo W)) := by
  have hdet := liftRep_det_ne_zero M (sub_ne_zero.mpr hne)
  rw [map_sub, map_mul, map_mul] at hdet
  obtain ⟨b, hb⟩ := matrix_basis _ _ hdet
  refine basis_of_traces (liftRep M) (liftRep_injective M) intTrace (liftRep_trace M)
    ![1, x, y, x * y] b ?_
  intro i
  rw [hb]
  fin_cases i
  · exact map_one (liftRep M)
  · rfl
  · rfl
  · exact map_mul (liftRep M) x y

#print axioms four_basis
end PrimeTwists.Elliptic
