import HComplexListIso
import HTauOrder
import HPeriods

/-!
# The cyclic Hecke sum on a period lattice

The quotient in the direction of 1/p multiplies the marking by p.
Coprimality with the level lets us replace this by the standard marking.
Each of the remaining quotients carries the standard marking directly.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Complex UpperHalfPlane TauCeti Isogeny
open scoped Classical UpperHalfPlane WeierstrassCurve

variable {B : ShortCurve} {n : ℕ}

theorem ctotal_along (P : Parameter B n) (hn : n ≠ 0) (p : ℕ) [Fact p.Prime]
    (hc : p.Coprime n) (a : ℤ) (τ : ℍ)
    (u : Fin (p+1) → τ.periodPair.ellipticLatticeModel.toAffine.Point) (hu : Directions p u) :
    ctotal P p a τ.periodPair.ellipticLatticeModel
      (τ.periodPair.weierstrassPoint (1 / (n : ℂ))) u hu = along P p a τ := by
  have hT := atTau_order τ hn
  have hv := period_directions p τ
  rw [ctotal_congr P p hc a _ hT u hu _ hv, ctotal, along, Fin.sum_univ_succ]
  apply congrArg (fun z => z - a • atTau P τ)
  apply congrArg₂ (· + ·)
  · obtain ⟨e,hd,hk,he⟩ := period_up p τ n
    rw [complex_quotient_eq P hc _ hT _ (hv.1 0) e hd hk, he]
    exact P.generator _ _ (atTau_order (up p τ) hn) p hc
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e,hd,hk,he⟩ := period_down p i τ n
    rw [complex_quotient_eq P hc _ hT _ (hv.1 i.succ) e hd hk, he]
    rfl

#print axioms ctotal_along
end PrimeTwists.Hecke
