import FCReflect
import FCImages
import FTEigen
import FCPair

/-!
# Fricke eigenvalue of the genus sum

The Fricke pullback acts on all three components of the differential
by the same scalar. The map itself transforms by that sign up to a
translation. The nontrivial genus character removes the translation.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Canonical Complex UpperHalfPlane TauCeti
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped Classical NumberField WeierstrassCurve UpperHalfPlane MatrixGroups
open scoped ModularForm

variable {B : ShortCurve} {n : ℕ} [NeZero n]

theorem fricke_parameter (P : Parameter B n) (g : Newform n 2) (hg : g.χ = 1)
    (ha : ∀ (p : ℕ) (hp : p.Prime),
      Canonical.fourier g p = ((primeReduction B p hp).frobeniusTrace : ℂ)) (s : ℤˣ)
    (he : normalizedFrickeOperatorCusp 2 g.toCuspForm = (-((s : ℤ) : ℂ)) • g.toCuspForm) :
    Reflects P s := by
  have hf := hol_atTau P (NeZero.ne n)
  have h₁ := hf.smul (frickeGL ℝ n) val_det_frickeGL_pos
  have h₂ := hf.zsmul (-(s:ℤ))
  have hd (i : Fin 3) : normalizedFrickeOperatorCusp 2 (derived P i) =
      (-((s : ℤ) : ℂ)) • derived P i := by
    rw [derived_newform P g hg ha i, map_smul, he, smul_comm]
  have heq (i : Fin 3) :
      diff i (fun τ => atTau P (frickeGL ℝ n • τ)) =
      (-((s : ℤ) : ℂ)) • diff i (atTau P) := by
    have h := congrArg (fun F : CuspForm ((Gamma1 n).map (mapGL ℝ)) 2 => (F : ℍ → ℂ)) (hd i)
    simp only [coe_normalizedFrickeOperatorCusp, FunLike.coe_smul, atkinLehnerNormalizer,
      sub_self, zpow_zero, one_smul] at h
    rw [← diff_slash hf (frickeGL ℝ n) val_det_frickeGL_pos]
    exact h
  have hz := (h₁.sub h₂).constant fun i τ => by
    rw [diff_sub i h₁ h₂, heq, diff_zsmul i hf, Pi.smul_apply, smul_eq_mul,
      Int.cast_neg, sub_self]
  obtain ⟨R,hR⟩ := hz
  exact reflects_of_tau P s ⟨R, fun τ => (sub_eq_iff_eq_add.mp (hR τ)).trans (add_comm _ _)⟩

theorem reflect {w : ShortCurve → ℤˣ} (hw : ClassicalModularity conductor w)
    (P : Parameter B (conductor B)) : Reflected P (w B) := by
  obtain ⟨hn,g,hg,hq,hf⟩ := hw B
  have ha (p : ℕ) (hp : p.Prime) : Canonical.fourier g p =
      ((primeReduction B p hp).frobeniusTrace : ℂ) := by
    rw [Canonical.fourier, hq p hp.ne_zero, curve_prime B p hp]
  exact (fricke_parameter P g hg ha (w B) hf).reflected

#print axioms fricke_parameter
#print axioms reflect
end PrimeTwists.ModularMap
