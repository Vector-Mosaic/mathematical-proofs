import FTForm
import FTGood
import FTCalc
import FTMultiplicity

/-!
# The Hecke relation identifies each component of the differential

At sufficiently large primes the constant term in the difference disappears
upon differentiation. Strong multiplicity one leaves only the original
normalized newform.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Canonical Complex UpperHalfPlane TauCeti
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped Classical NumberField WeierstrassCurve UpperHalfPlane MatrixGroups
open scoped ModularForm

variable {B : ShortCurve} {n : ℕ} [NeZero n]

theorem hecke_apply (F : CuspForm ((Gamma1 n).map (mapGL ℝ)) 2)
    (hF : ∀ d : (ZMod n)ˣ, diamondOpCusp 2 d F = F)
    (p : ℕ) [h : Fact p.Prime] (hc : p.Coprime n) (τ : ℍ) :
    heckeTCuspNat 2 p (_hn := ⟨h.out.ne_zero⟩) F τ =
    p * F (up p τ) + (∑ j : Fin p, F (down p j τ)) / p := by
  let _ : NeZero p := ⟨h.out.ne_zero⟩
  rw [coe_heckeTCuspNat_prime _ h.out, Pi.add_apply, diamondOpCuspNat, dite_eq_left hc, hF,
    add_comm, scaleRep, slash_natDiagGL_d_one_apply,
    show scaleGL p • τ = up p τ by exact UpperHalfPlane.ext (coe_scaleGL_smul (d := p) τ),
    show (2:ℤ)-1 = 1 by decide, zpow_one]
  congr 1
  rw [heckeSlashUpperTri, Finset.sum_apply, div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [slash_upperTriRep_apply]
  exact congrArg ((p:ℂ)⁻¹ * ·) (congrArg F (UpperHalfPlane.ext (coe_upperTriRep_smul p j τ)))

theorem derived_newform (P : Parameter B n) (g : Newform n 2) (hg : g.χ = 1)
    (ha : ∀ (p : ℕ) (hp : p.Prime),
      Canonical.fourier g p = ((primeReduction B p hp).frobeniusTrace : ℂ)) (i : Fin 3) :
    derived P i = (qExpansion 1 (derived P i)).coeff 1 • g.toCuspForm := by
  obtain ⟨N,hN⟩ := along_hecke P (NeZero.ne n)
  refine eventual_multiplicity g hg (derived P i) (derived_diamond P i) N ?_
  intro p hp hc hb
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨R,hR⟩ := hN p hb hp
  have he : g.eigenvalue ⟨p,hp.pos⟩ hc = ((primeReduction B p hp).frobeniusTrace : ℂ) :=
    (g.qExpansion_coeff_eq_eigenvalue ⟨p,hp.pos⟩ hc).symm.trans (ha p hp)
  apply DFunLike.ext
  intro τ
  rw [hecke_apply _ (derived_diamond P i) p hc, he, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact diff_hecke P (hol_atTau P (NeZero.ne n)) p _ hR i τ

#print axioms hecke_apply
#print axioms derived_newform
end PrimeTwists.ModularMap
