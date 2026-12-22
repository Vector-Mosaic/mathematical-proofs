import CovolumeIndex
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Reduction of the four special linear factors and faithfulness on signs -/
noncomputable section
open Matrix TwoMarked.Orbit
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def reduce : Four R →* Four S where
  toFun g i := Matrix.SpecialLinearGroup.map f (g i)
  map_one' := by funext i; exact map_one _
  map_mul' x y := by funext i; exact map_mul _ _ _

theorem reduce_val (g : Four R) (i : Fin 4) :
    (reduce f g i).val = f.mapMatrix (g i).val := rfl

theorem sl_surjective [IsLocalRing R] [Nontrivial S] (hf : Function.Surjective f) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  let := IsLocalHom.of_surjective f hf
  intro g
  choose A hA using fun i j => hf (g.val i j)
  let M : Orbit.Small R := Matrix.of A
  have hM : f.mapMatrix M = g.val := by ext i j; exact hA i j
  have hd : f M.det = 1 := by rw [f.map_det, hM, g.property]
  let u := (isUnit_of_map_unit f _ (hd.symm ▸ isUnit_one)).unit
  have he : (u : R) = M.det := rfl
  have hu : f (↑u⁻¹ : R) = 1 := by
    calc
      _ = f (↑u⁻¹ : R) * f (u : R) := by rw [he,hd,mul_one]
      _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hdg : f.mapMatrix (diag (↑u⁻¹ : R)) = 1 := by
    rw [← diag_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,hu]
  refine ⟨⟨diag (↑u⁻¹ : R) * M,by rw [det_mul,diag_det,← he,Units.inv_mul]⟩,?_⟩
  apply Subtype.ext
  change f.mapMatrix (diag (↑u⁻¹ : R) * M) = g.val
  rw [map_mul,hdg,one_mul,hM]

theorem reduce_surjective [IsLocalRing R] [Nontrivial S] (hf : Function.Surjective f) :
    Function.Surjective (reduce f) := by
  intro g
  choose b hb using fun i => sl_surjective f hf (g i)
  exact ⟨b,funext hb⟩

theorem reduce_index [IsLocalRing R] [Nontrivial S] (hf : Function.Surjective f) :
    (reduce f).ker.index = Nat.card SL(2,S) ^ 4 := by
  rw [Subgroup.index_ker,(reduce f).range_eq_top_of_surjective (reduce_surjective f hf),
    Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (Four S)) ≃* Four S).toEquiv,
    Nat.card_fun, Nat.card_fin]

theorem reduce_ker [NoZeroDivisors R] (h2 : (2:S) ≠ 0) :
    (reduce f).ker ⊓ forget.ker = ⊥ := by
  apply le_bot_iff.mp
  rintro g ⟨(hb : reduce f g = 1),hk⟩
  obtain ⟨u,hu⟩ := center_ker (g := liftFour g) hk
  have h : u = 1 := by
    funext i
    have hu2 : (u i : R)^2 = 1 := by
      rw [← dets_center,hu,dets_liftFour,Pi.one_apply,Units.val_one]
    apply Units.ext
    rcases sq_eq_one_iff.mp hu2 with h|h
    · exact h
    have e : f ((g i.castSucc).val 0 0) = 1 := by
      change (reduce f g i.castSucc).val 0 0 = 1
      rw [hb]; rfl
    have e' := congrArg (fun m : G' R => m.val i.castSucc 0 0) hu
    simp [center,expand_castSucc,h] at e'
    rw [← e', map_neg,map_one] at e
    exact (h2 (by linear_combination -e)).elim
  rw [h] at hu
  apply liftFour_injective
  rw [← hu,map_one]
  ext i j k
  simp [center]

end TwoMarked.Covolume
