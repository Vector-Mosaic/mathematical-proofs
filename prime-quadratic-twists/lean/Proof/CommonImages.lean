import ClassCharacter

/-!
# Consequences with a common system of individual class images

The collection of class sums, its closure under interchanging the
discriminants, and the compatibility of the ideal representatives,
heights and reduction data are consequences here.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve
open Varying
variable {B : ShortCurve} {D d : ℤ} {τ : Types} {X : Images}

theorem common_images (hf : FrobeniusLaw X) (hr : ReductionLaw τ X) (hz : DerivativeLaw X) :
    ∃ C : CMCollection, ReductionInput conductor C ∧ Reversible C ∧
      Rankin.HeightFormula conductor C :=
  ⟨collection X, reduction_of_geometry (artin hf) (geometry hr),
    reversible X, height (height_of_derivative (artin hf) hz)⟩

theorem class_seed (hf : FrobeniusAt B X) (hr : ReductionAt B τ X)
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0) :
    HasSeed B := by
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  let a := artin_at hf
  have red := local_reduction (geometry_at hr).lifts
  have h : collection X B D d (Z.toClass a) := ⟨S,R,Z,a,rfl⟩
  rw [S.value_eq R X, Z.h] at hy
  exact ⟨conductor B,D,d,conductor_ne B,S.h,hb,Z.toClass a,hy,
    lifts_of_local red S.h _ h, lifts_of_local red (reverse_pair S.h hb) _
      (reversible X B D d S.h hb _ h)⟩

def Sheet.project (S : Sheet B D d) (X : Images) :=
  S.value X - D.sign • Tate.act B.model cc (S.value X)

theorem projection_eq (S : Sheet B D d) (R : Reps B S.F) (Z : Realization X S R)
    (a : ArtinAt B X) : part (Z.toClass a) = S.project X := by
  rw [part, (Z.toClass a).qD.at_conj_of_apply (Tate.conjugation_apply Tate.embedding),
    Sheet.project, S.value_eq R X, Z.h]
  rfl

/-- When the component is specified, one keeps the original local
conditions and the original sign. No rank or analytic input is used. -/
theorem from_projection (hnf : NewformInput ComplexAdic.embedding)
    (hf : FrobeniusAt B X) (hr : ReductionAt B τ X)
    {ε : ℤˣ} {m₀ M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hn : (conductor B).primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (S : Sheet B D ((ε : ℤ) * m₀)) (hY : addOrderOf (S.project X) = 0) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors m₀ p ∧
      ∃ hd : (((ε : ℤ) * (p : ℤ) : ℤ) : ℚ) ≠ 0,
        0 < (B.twist ((ε : ℤ) * (p : ℤ) : ℤ) hd).rank := by
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  let a := artin_at hf
  have red := local_reduction (geometry_at hr).lifts
  rw [← projection_eq S R Z a] at hY
  exact positive_local hnf (conductor_ne B) hM h8 hn hc S.h (Z.toClass a) hY
    (lifts_of_local red S.h _ ⟨S,R,Z,a,rfl⟩)

#print axioms common_images
#print axioms class_seed
#print axioms projection_eq
#print axioms from_projection
end PrimeTwists.Canonical
