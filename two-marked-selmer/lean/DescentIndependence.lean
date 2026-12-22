import DescentIndex

/-!
# Integral independence from the two finite tests

Use one prime to exclude rational two-torsion and the other to detect
the three nonzero parity patterns. Dividing a relation by two then gives
a strictly smaller relation unless both coefficients were zero.
-/

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

theorem parity {B : Type} [AddCommGroup B] (v : B) (h : v + v = 0) (n : ℤ) :
    n • v = (n%2) • v := by
  calc
    _ = (n%2 + n/2 * 2) • v := by rw [show n%2 + n/2 * 2 = n by omega]
    _ = _ := by rw [add_zsmul,mul_zsmul,two_zsmul,h,smul_zero,add_zero]

theorem relations {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (ht : ∀ v : A, v+v=0 → v=0)
    (P Q : A) (hp : f P + f P = 0) (hq : f Q + f Q = 0)
    (hu : f P ≠ 0) (hv : f Q ≠ 0) (hw : f P + f Q ≠ 0)
    (a b : ℤ) (he : a • P + b • Q = 0) : a = 0 ∧ b = 0 := by
  by_cases hz : a=0 ∧ b=0
  · exact hz
  have h := congrArg f he
  rw [map_add,map_zsmul,map_zsmul,map_zero,parity _ hp,parity _ hq] at h
  have heven : a%2 = 0 ∧ b%2 = 0 := by
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
      rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;>
      simp [ha,hb,hu,hv,hw] at h ⊢
  have hh : (a/2) • P + (b/2) • Q = 0 := by
    apply ht
    rw [← two_zsmul,smul_add,← mul_zsmul,← mul_zsmul,
      show 2*(a/2)=a by omega,show 2*(b/2)=b by omega]
    exact he
  obtain ⟨ha,hb⟩ := relations f ht P Q hp hq hu hv hw (a/2) (b/2) hh
  omega
termination_by a.natAbs + b.natAbs
decreasing_by omega

variable {x : Label} {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem no_relation {F : Type} [Field F] [CharZero F]
    (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)
    (ht : ∀ v : Rational x, v + v = 0 → v = 0)
    (P Q : Rational x) (hi : Independent F P Q)
    (a b : ℤ) (he : a • P + b • Q = 0) : a = 0 ∧ b = 0 := by
  let f : Rational x →+ Sel₂ x := (kummer hΔ).comp mk2
  obtain ⟨ha,hb,_,hs⟩ := distinct_images hΔ hv P Q hi
  exact relations f ht P Q (killed_by_two x _) (killed_by_two x _)
    (fun h => ha (by change localize F hΔ hv (f P) = 0; rw [h,map_zero]))
    (fun h => hb (by change localize F hΔ hv (f Q) = 0; rw [h,map_zero]))
    (fun h => hs (by
      change localize F hΔ hv (f P) + localize F hΔ hv (f Q) = 0
      rw [← map_add,h,map_zero])) a b he

theorem marks_linearIndependent (hp : 101 ≤ p) (hℓ : 101 ≤ ℓ)
    (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (hy : Frequency.residue ℓ x ∈ Witness.irredGood ℓ)
    (h₁ : (curve x).toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
    (h₂ : (curve x).toAffine.Nonsingular (x.2.2.2 : ℚ) 0) :
    LinearIndependent ℤ (![Point.some _ _ h₁,Point.some _ _ h₂] : Fin 2 → Rational x) := by
  have ht : ∀ v : Rational x, v+v=0 → v=0 := Witness.noTwo hℓ hy
  rw [Fintype.linearIndependent_iff]
  intro c he
  rw [Fin.sum_univ_two] at he
  obtain ⟨h0,h1⟩ := no_relation (split_smooth hp hx) (padic x p) ht _ _
    (markIndependent hp hx h₁ h₂) (c 0) (c 1) he
  intro i
  fin_cases i
  · exact h0
  · exact h1

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.marks_linearIndependent
