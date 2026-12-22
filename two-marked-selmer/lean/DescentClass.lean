import Selmer
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic

/-!
# Faithfulness on global cohomology

Transport the cocycles of Selmer.lean to the discrete torsion coefficient
module over the separable closure, preserving the action and coboundaries.
-/

noncomputable section

open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

/-- The rational generic fibre of the integral equation of this label. -/
def curve (x : Label) : WeierstrassCurve ℚ := (model x)⁄ℚ

theorem elliptic {x : Label} (h : (model x).Δ ≠ 0) : (curve x).IsElliptic := by
  rw [isElliptic_iff]
  change IsUnit ((model x).map (algebraMap ℤ ℚ)).Δ
  rw [map_Δ, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr h

/-- Equal equations over the same field have identical geometric point
coordinates, including when reached by different base changes. -/
def pointCast {F : Type} [Field F] [DecidableEq F] {x : Label} {V : WeierstrassCurve F}
    (e : (model x)⁄F = V) : Points x F ≃+ V.toAffine.Point :=
  AddEquiv.cast (M := fun U : WeierstrassCurve F => U.toAffine.Point) e

theorem pointCast_some {F : Type} [Field F] [DecidableEq F] {x : Label} {V : WeierstrassCurve F}
    (e : (model x)⁄F = V) {a b : F} (h : ((model x)⁄F).toAffine.Nonsingular a b) :
    ∃ h' : V.toAffine.Nonsingular a b, pointCast e (.some a b h) = .some a b h' := by
  subst V
  exact ⟨h,rfl⟩

theorem curve_eq (x : Label) : (model x)⁄K = (curve x)⁄K := by
  change (model x).map (algebraMap ℤ K) =
    ((model x).map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)
  rw [WeierstrassCurve.map_map]
  exact congrArg (model x).map (RingHom.ext_int _ _)

/-- In characteristic zero all algebraic numbers are separable. -/
def sep : SeparableClosure ℚ ≃ₐ[ℚ] K :=
  AlgEquiv.ofBijective (separableClosure ℚ K).val
    ⟨(separableClosure ℚ K).val.injective, fun a =>
      ⟨⟨a, Algebra.IsSeparable.isSeparable ℚ a⟩,rfl⟩⟩

def toG : AbsoluteGaloisGroup ℚ →* G :=
  (absoluteGaloisGroupRestrictEquiv ℚ).symm.toMulEquiv.toMonoidHom

theorem sep_act (g : AbsoluteGaloisGroup ℚ) (a : K) :
    sep.symm (toG g a) = g (sep.symm a) := by
  obtain ⟨b,rfl⟩ := sep.surjective a
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_eq]
  exact absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ g b

def globalPoint (x : Label) : Points x K ≃+ (curve x).PointCoeff :=
  let V := curve x
  let i := Point.map (W' := V.toAffine) sep.symm.toAlgHom
  (pointCast (curve_eq x)).trans <|
    (AddEquiv.ofBijective i ⟨Point.map_injective _,fun Q =>
      ⟨Point.map sep.toAlgHom Q, by
        rcases Q with _ | ⟨a,b,h⟩
        · rfl
        · simp only [i,Point.map_some]
          congr <;> exact sep.symm_apply_apply _⟩⟩).trans V.pointCoeffEquiv

theorem globalPoint_some {x : Label} {a b : K}
    (h : ((model x).toAffine.baseChange K).Nonsingular a b) :
    ∃ h', globalPoint x (.some a b h) =
      (curve x).pointCoeffEquiv (.some (sep.symm a) (sep.symm b) h') := by
  obtain ⟨h',he⟩ := pointCast_some (curve_eq x) h
  change ∃ _, (curve x).pointCoeffEquiv (Point.map sep.symm.toAlgHom
    (pointCast (curve_eq x) (.some a b h))) = _
  rw [he,Point.map_some]
  exact ⟨_,rfl⟩

theorem globalPoint_act (x : Label) (g : AbsoluteGaloisGroup ℚ) (P : Points x K) :
    globalPoint x (act x (toG g) P) = g • globalPoint x P := by
  rcases P with _ | ⟨a,b,h⟩
  · change globalPoint x (act x (toG g) 0) = g • globalPoint x 0
    rw [map_zero,map_zero,smul_zero]
  unfold act
  rw [Point.map_some]
  obtain ⟨_,h₁⟩ := globalPoint_some (x := x) h
  rw [h₁,smul_pointCoeffEquiv,Point.map_some]
  obtain ⟨_,h₂⟩ := globalPoint_some (x := x)
    (((model x).toAffine.baseChange_nonsingular (f := (toG g).toAlgHom)
      (toG g).toAlgHom.injective a b).2 h)
  rw [h₂]
  simp only [AlgEquiv.coe_toAlgHom,sep_act]


theorem isCocycle {x : Label} (z : everywhere x) : z.val ∈ cocycles x :=
  (AddSubgroup.mem_inf.mp (AddSubgroup.mem_inf.mp z.property).1).1

/-- Transport into continuous cocycles with coefficients in E[2]. -/
def asCocycle (x : Label) :
    everywhere x →+ Z1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2) where
  toFun z := ⟨fun g => ⟨globalPoint x (z.val (toG g)), AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [two_nsmul,← map_add,(isCocycle z).2.1,map_zero])⟩, by
      refine mem_Z1_iff.mpr ⟨?_, fun g h => ?_⟩
      · apply Continuous.subtype_mk
        have hc : Continuous toG := (absoluteGaloisGroupRestrictEquiv ℚ).symm.continuous
        exact (((isCocycle z).1.comp_continuous hc).comp (globalPoint x)).continuous
      · apply Subtype.ext
        change globalPoint x (z.val (toG (g*h))) = g • globalPoint x (z.val (toG h)) +
          globalPoint x (z.val (toG g))
        rw [map_mul,(isCocycle z).2.2,map_add,globalPoint_act,add_comm]⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    exact map_zero (globalPoint x)
  map_add' a b := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    exact map_add (globalPoint x) (a.val (toG g)) (b.val (toG g))

def asClass (x : Label) :
    everywhere x →+ H1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2) :=
  (H1pi _ _).comp (asCocycle x)

/-- Passing to TauCeti cohomology kills exactly our global torsion
coboundaries. The equivalence is proved in both directions. -/
theorem asClass_ker (x : Label) : (asClass x).ker = (coboundary x).range := by
  ext z
  rw [AddMonoidHom.mem_ker,asClass,AddMonoidHom.comp_apply,H1pi,
    QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff]
  constructor
  · rintro ⟨P,hP⟩
    let T := (globalPoint x).symm P.val
    have hT : T + T = 0 := by
      have h := AddSubgroup.torsionBy.nsmul_iff.mp P.property
      rw [two_nsmul] at h
      rw [show T = (globalPoint x).symm P.val from rfl,← map_add,h,map_zero]
    refine ⟨⟨T,hT⟩,?_⟩
    apply Subtype.ext
    funext σ
    obtain ⟨g,hg⟩ := (absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective σ
    change toG g = σ at hg
    rw [← hg]
    change act x (toG g) T - T = z.val (toG g)
    apply (globalPoint x).injective
    rw [map_sub,globalPoint_act,show globalPoint x T = P.val from
      (globalPoint x).apply_symm_apply P.val]
    exact congrArg Subtype.val (hP g)
  · rintro ⟨T,rfl⟩
    have hT : 2 • globalPoint x T.val = 0 := by
      rw [two_nsmul,← map_add,show T.val + T.val = 0 from T.property,map_zero]
    refine ⟨⟨globalPoint x T.val,AddSubgroup.torsionBy.nsmul_iff.mpr hT⟩,fun g => ?_⟩
    apply Subtype.ext
    change g • globalPoint x T.val - globalPoint x T.val =
      globalPoint x (act x (toG g) T.val - T.val)
    rw [map_sub,globalPoint_act]

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.elliptic
#print axioms TwoMarked.Selmer.Descent.asClass_ker
