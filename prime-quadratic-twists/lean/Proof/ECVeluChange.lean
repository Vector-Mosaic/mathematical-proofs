import ECManyAffine
import ECChangeCoords
import ECChangeIntegral
import ECVeluScalar

/-!
# The change from Vélu normalization to the actual target is integral

The abscissas of two images on each side distinguish the scale from a
translation. The whole change then descends and identifies the two
special fibres by its effect on the nonzero prime-to-p torsion.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

namespace Good

variable {M N : Good s}
variable (e : M.Iso N)

private theorem original_change (C : VariableChange Tate.K)
    (hC : C • (veluCurve M.W.toAffine e.ker) = N.W)
    (he : (variableChangeIsogeny C hC).comp (quotient e) = e)
    (i : Outside e) :
    Changed C ((quotient e).toPointHom i.val) (e.toPointHom i.val) := by
  have hs := sep_zero e
  have ht := sep_zero (variableChangeIsogeny C hC)
  have hQ : e.toPointHom i.val ≠ 0 :=
    fun h => i.property.2 ((e.mem_ker_iff_toPointHom_eq_zero _).mpr h)
  have hP : (quotient e).toPointHom i.val ≠ 0 := by
    intro hz
    have hm := ((quotient e).mem_ker_iff_toPointHom_eq_zero _).mpr hz
    rw [quotient, ker_veluIsogeny] at hm
    exact i.property.2 hm
  apply (changed_iff C hC _ hP _ hQ).mpr
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom,
    ← Hom.pointMap_ofIsogeny_eq_toPointHom (quotient e),
    ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, he,
    Hom.pointMap_ofIsogeny_eq_toPointHom]

theorem integral_change (hc : p.Coprime e.degree) :
    ∃ D : VariableChange s.v.valuationSubring,
      e.pullbackDifferential (invariantDifferential N.W.toAffine) =
        ((D.u : s.v.valuationSubring) : Tate.K) • invariantDifferential M.W.toAffine ∧
      ∀ i : Outside e, Changed (D.map (residue _)) (R e i) (T e i) := by
  have hs := sep_zero e
  obtain ⟨C,⟨hC,he⟩,_⟩ :=
    existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable e
  choose X Y hX hY kX kY using fun i : Outside e =>
    specialize_quotient e hc i.val i.property.1 i.property.2
  choose x y hx hy kx ky using fun i : Outside e =>
    reduce_coords s (W := N.W) (e.toPointHom i.val) (T_ne e i)
  have h (i : Outside e) :
      (X i : Tate.K) = (C.u : Tate.K)^2 * x i + C.r ∧
      (Y i : Tate.K) = (C.u : Tate.K)^3 * y i + C.s * ((C.u : Tate.K)^2 * x i) + C.t := by
    rw [hX,hY,hx,hy]
    exact original_change e C hC he i
  obtain ⟨⟨i,j,hij⟩,⟨a,b,hab⟩⟩ := distinct_x e hc
  obtain ⟨D,hD⟩ := change_integral s C x y X Y h
    ⟨i,j,by rw [kx,kx]; exact hij⟩ ⟨a,b,by rw [kX,kX]; exact hab⟩
  refine ⟨D,?_,?_⟩
  · have hh : ((D.u : s.v.valuationSubring) : Tate.K) = (C.u : Tate.K) := by
      rw [← hD]
      rfl
    rw [hh, ← he, pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential, map_smul,
      velu_pullback (by norm_num)]
  · intro k
    have hz := change_residue s C D hD (x k) (y k) (X k) (Y k) (h k)
    dsimp only at hz
    rw [kx, ky, kX, kY] at hz
    exact hz

end Good

end PrimeTwists.Elliptic.Specialize
