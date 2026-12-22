import UpperCharacter
import FieldSelmerCard
import UpperExceptional

/-! # Two unramified quadratic characters suffice

For every label with a rational root of the cubic, we deduce the required
embedding from the rational torsion filtration and the Kummer group bound
over ℚ. The character on the fixed line is computed only on differences
within a fibre of the quotient character. -/

noncomputable section
open TauCeti TauCeti.ContCohomology WeierstrassCurve NumberField
open scoped Classical WeierstrassCurve NumberField
namespace TwoMarked.UpperBound
open Selmer.Descent

variable {x : Label}

theorem char_ext {f g : Char} (he : H1pi _ _ f = H1pi _ _ g) (σ : Γ) :
    f.val σ = g.val σ := by
  rw [H1pi,QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,H1pi_eq_iff,
    mem_B1_iff] at he
  obtain ⟨a,ha⟩ := he
  have he := ha σ
  rw [mu2_smul_eq_self,sub_self,Pi.sub_apply] at he
  exact sub_eq_zero.mp he.symm

theorem cocycle_injective {z w : Selmer.everywhere x}
    (h : ∀ g, (cocycle z).val g = (cocycle w).val g) : z = w := by
  apply Subtype.ext
  funext σ
  obtain ⟨g,hg⟩ := (absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective σ
  change toG g = σ at hg
  rw [← hg]
  exact (globalPoint x).injective (congrArg Subtype.val (h g))

namespace Line

variable (l : Line x)

def first (c : Selmer.Sel₂ x) : Unram x :=
  ⟨H1pi _ _ (l.quotientChar c.out), mem_unram _ (fun v hv g => by
    change l.χ ((cocycle c.out).val (restrictInertia v g)) = 0
    rw [cocycle,vanish _ hv,map_zero])⟩

def offset (c : Selmer.Sel₂ x) : Selmer.everywhere x :=
  c.out - (Function.invFun l.first (l.first c)).out

lemma offset_zero (c : Selmer.Sel₂ x) (g : Γ) : (l.quotientChar (l.offset c)).val g = 0 := by
  have he : l.first c = l.first (Function.invFun l.first (l.first c)) :=
    (Function.invFun_eq ⟨c,rfl⟩).symm
  change l.χ ((asCocycle x (c.out - (Function.invFun l.first (l.first c)).out)).val g) = 0
  rw [map_sub,AddSubgroup.coe_sub,Pi.sub_apply,map_sub,sub_eq_zero]
  exact char_ext (f := l.quotientChar c.out)
    (g := l.quotientChar (Function.invFun l.first (l.first c)).out)
    (congrArg Subtype.val he) g

def second (c : Selmer.Sel₂ x) : Unram x :=
  ⟨H1pi _ _ (l.kernelChar (l.offset c) (l.offset_zero c)), mem_unram _ (fun v hv g => by
    change sign ((asCocycle x (l.offset c)).val (restrictInertia v g)) = 0
    rw [vanish _ hv]
    simp [sign])⟩

def code : Selmer.Sel₂ x ↪ Unram x × Unram x where
  toFun c := (l.first c, l.second c)
  inj' := by
    intro c d he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hoff : l.offset c = l.offset d := by
      apply cocycle_injective
      intro g
      apply l.sign_inj (l.offset_zero c g) (l.offset_zero d g)
      exact char_ext (f := l.kernelChar (l.offset c) (l.offset_zero c))
        (g := l.kernelChar (l.offset d) (l.offset_zero d)) (congrArg Subtype.val h₂) g
    unfold offset at hoff
    rw [h₁] at hoff
    have hout := sub_left_inj.mp hoff
    exact c.out_eq.symm.trans ((congrArg (Quotient.mk _) hout).trans d.out_eq)

end Line

lemma rat_h₂ : FieldSelmer.h₂ ℚ = 1 := by
  have h : Nat.card (ClassGroup (𝓞 ℚ)) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Rat.classNumber_eq
  have : Subsingleton (ClassGroup (𝓞 ℚ)) := (Nat.card_eq_one_iff_unique.mp h).1
  exact Nat.card_unique

attribute [-instance] DivisionRing.toRatAlgebra in
lemma unram_code (hΔ : (model x).Δ ≠ 0) :
    Nonempty (Unram x ↪ SquareCode (2 * (model x).Δ.natAbs)) := by
  let n := 2 * (model x).Δ.natAbs
  have hn : n ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
  have hU : Finite (Unram x) :=
    finite_unramifiedOutsideKummerCohomology (τ := atPlace)
      (FieldSelmer.support_bound ℚ hn).1 (n := 2) (by norm_num)
  have he : Nat.card (Unram x) ≤ 2^(1 + n.primeFactors.card) := by
    have hh := FieldSelmer.kummer_order ℚ atPlace hn (dvd_mul_right 2 _)
    rw [Module.finrank_self,one_mul,rat_h₂,mul_one] at hh
    exact hh
  let : Fintype (Unram x) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [Nat.card_eq_fintype_card,pow_add,pow_one] at he
  simpa only [SquareCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using he

theorem square_input : SquareInput := by
  intro x hΔ hr
  obtain ⟨l⟩ := hasLine hΔ hr
  obtain ⟨e⟩ := unram_code hΔ
  exact ⟨l.code.trans (e.prodMap e)⟩

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.square_input
