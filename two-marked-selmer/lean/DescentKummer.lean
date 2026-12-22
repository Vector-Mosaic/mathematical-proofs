import Descent

/-!
# The Kummer map into the actual all-place quotient

Use a geometric half Q of P to exhibit the class explicitly. Its value in
the global torsion cohomology group identifies it uniquely, independently
of the chosen half. In particular we have an additive injection from the
rational points modulo doubles into the quotient in Selmer.lean.
-/

noncomputable section
open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

abbrev Rational (x : Label) := (curve x).toAffine.Point

abbrev Mod2 (M : Type) [AddCommGroup M] := M ⧸ (nsmulAddMonoidHom (α := M) 2).range

def mk2 {M : Type} [AddCommGroup M] : M →+ Mod2 M := QuotientAddGroup.mk' _

theorem mk2_zero {M : Type} [AddCommGroup M] (P : M) :
    mk2 P = 0 ↔ ∃ Q : M, Q + Q = P := by
  rw [mk2,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply,two_nsmul]

theorem twoUnit (F : Type) [Field F] [CharZero F] : IsUnit ((2 : ℕ) : F) :=
  (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)).isUnit

def intoH (x : Label) : Sel₂ x →+ H1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2) :=
  QuotientAddGroup.lift _ (asClass x) (asClass_ker x).ge

theorem intoH_inj (x : Label) : Function.Injective (intoH x) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (asClass_ker x).symm

theorem intoH_mk {x : Label} (z : everywhere x) :
    intoH x (QuotientAddGroup.mk z) = asClass x z := rfl

section Factorization
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : B →+ C) (hi : Function.Injective i)
    (f : A →+ C) (h : ∀ a, f a ∈ i.range)

/-- Factor through an injective homomorphism once its range condition
has been proved. -/
def factor : A →+ B :=
  (AddMonoidHom.ofInjective hi).symm.toAddMonoidHom.comp (f.codRestrict i.range h)

theorem factor_commutes (a : A) : i (factor i hi f h a) = f a :=
  congrArg Subtype.val ((AddMonoidHom.ofInjective hi).apply_symm_apply (f.codRestrict i.range h a))

end Factorization

variable {x : Label}

def rationalImage (x : Label) : Rational x →+ Points x K :=
  (globalPoint x).symm.toAddMonoidHom.comp (curve x).basePointCoeff

theorem rationalImage_fixed (P : Rational x) (σ : G) :
    act x σ (rationalImage x P) = rationalImage x P := by
  obtain ⟨g,hg⟩ := (absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective σ
  change toG g = σ at hg
  rw [← hg]
  apply (globalPoint x).injective
  rw [globalPoint_act,rationalImage,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply,smul_basePointCoeff]

theorem hasHalf (hΔ : (model x).Δ ≠ 0) (P : Rational x) :
    ∃ Q : Points x K, Q + Q = rationalImage x P := by
  let : (curve x).IsElliptic := elliptic hΔ
  obtain ⟨Q,hQ⟩ := ((curve x).kummerShortExact 2 (twoUnit ℚ)).proj_surjective
    ((curve x).basePointCoeff P)
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply,two_nsmul] at hQ
  refine ⟨(globalPoint x).symm Q,?_⟩
  rw [← map_add,hQ]
  rfl

/-- The local witness at each place is the image of Q. -/
def halfCocycle {P : Rational x} {Q : Points x K} (hQ : Q + Q = rationalImage x P) :
    everywhere x := by
  refine ⟨fun σ => act x σ Q - Q,?_⟩
  have loc (F : Type) [Field F] [CharZero F] :
      (fun σ => act x σ Q - Q) ∈ trivialAt F x := by
    refine ⟨push F x Q,fun τ => ?_⟩
    rw [map_sub,equivariant]
  refine AddSubgroup.mem_inf.mpr
    ⟨AddSubgroup.mem_inf.mpr ⟨?_,loc ℝ⟩,AddSubgroup.mem_iInf.mpr ?_⟩
  · refine ⟨(act_lc x Q).comp (fun T => T - Q),?_,?_⟩
    · intro σ
      rw [sub_add_sub_comm,← map_add,hQ,rationalImage_fixed,sub_self]
    · intro σ τ
      simp only [act_mul,map_sub]
      abel
  · intro p
    let : Fact p.val.Prime := ⟨p.property⟩
    exact loc (Padic p.val)

theorem halfClass [h : (curve x).IsElliptic] {P : Rational x} {Q : Points x K}
    (hQ : Q + Q = rationalImage x P) :
    asClass x (halfCocycle hQ) = (curve x).kummerMap 2 (twoUnit ℚ) P := by
  have e : 2 • globalPoint x Q = (curve x).basePointCoeff P := by
    rw [two_nsmul,← map_add,hQ,rationalImage,AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  rw [kummerMap_eq_H1pi _ e,asClass,AddMonoidHom.comp_apply]
  apply congrArg (H1pi _ _)
  apply Subtype.ext
  funext g
  apply Subtype.ext
  change globalPoint x (act x (toG g) Q - Q) =
    g • globalPoint x Q - globalPoint x Q
  rw [map_sub,globalPoint_act]

def kummer (hΔ : (model x).Δ ≠ 0) : Mod2 (Rational x) →+ Sel₂ x := by
  letI : (curve x).IsElliptic := elliptic hΔ
  refine factor (intoH x) (intoH_inj x) ((curve x).kummerClassMap 2 (twoUnit ℚ)) ?_
  intro c
  obtain ⟨P,rfl⟩ := (QuotientAddGroup.mk'_surjective _) c
  obtain ⟨Q,hQ⟩ := hasHalf hΔ P
  exact ⟨QuotientAddGroup.mk (halfCocycle hQ),halfClass hQ⟩

theorem kummer_commutes (hΔ : (model x).Δ ≠ 0) (c : Mod2 (Rational x)) :
    letI := elliptic hΔ
    intoH x (kummer hΔ c) = (curve x).kummerClassMap 2 (twoUnit ℚ) c := by
  let := elliptic hΔ
  unfold kummer
  exact factor_commutes _ _ _ _ _

theorem kummer_injective (hΔ : (model x).Δ ≠ 0) : Function.Injective (kummer hΔ) := by
  let := elliptic hΔ
  intro a b hab
  apply (curve x).kummerClassMap_injective 2 (twoUnit ℚ)
  rw [← kummer_commutes hΔ,← kummer_commutes hΔ,hab]

theorem kummer_mk (hΔ : (model x).Δ ≠ 0) {P : Rational x} {Q : Points x K}
    (hQ : Q + Q = rationalImage x P) :
    kummer hΔ (mk2 P) = QuotientAddGroup.mk (halfCocycle hQ) := by
  let := elliptic hΔ
  apply intoH_inj x
  rw [kummer_commutes,intoH_mk,halfClass]
  rfl

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.kummer_injective
#print axioms TwoMarked.Selmer.Descent.kummer_mk
