import CovolumeNormalize
import Mathlib.GroupTheory.Index

/-!
# The index of the determinant-one packet

The obstruction to lifting an effective element by four special linear
matrices consists of the first three determinants modulo squares. The
kernel of the lift consists of the corresponding three square roots of 1.
-/
noncomputable section
open Matrix TwoMarked.Orbit
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable {R : Type} [CommRing R]

def forget : Four R →* G R := project.comp liftFour

def squares (R : Type) [CommRing R] : Subgroup Rˣ := (powMonoidHom 2).range

abbrev Roots (R : Type) [CommRing R] := ↥(powMonoidHom (α := Rˣ) 2).ker

theorem dets_center_units (u : Units3 R) (i : Fin 3) : dets (center u) i = u i ^ 2 := by
  apply Units.ext
  rw [dets_center, Units.val_pow_eq_pow_val]

theorem dets_center_pow (u : Units3 R) : dets (center u) = u ^ 2 :=
  funext fun i => dets_center_units u i

theorem comap_forget :
    forget.range.comap (project (K := R)) =
      (Subgroup.pi Set.univ (fun _ : Fin 3 => squares R)).comap dets := by
  ext g
  change (∃ b, project (liftFour b) = project g) ↔
    (∀ i : Fin 3, i ∈ Set.univ → ∃ u : Rˣ, u ^ 2 = dets g i)
  constructor
  · rintro ⟨b,hb⟩ i _
    obtain ⟨u,hu⟩ := center_ker (g := g * (liftFour b)⁻¹)
      (by rw [map_mul,map_inv,hb,mul_inv_cancel])
    exact ⟨u i,by rw [← dets_center_units,hu,map_mul,map_inv,dets_liftFour,inv_one,mul_one]⟩
  · intro h
    choose u hu using fun i => h i (Set.mem_univ _)
    have he : dets (center u) = dets g := funext fun i => (dets_center_units _ _).trans (hu i)
    refine ⟨stripDet ((center u)⁻¹ * g) (by rw [map_mul,map_inv,he,inv_mul_cancel]),?_⟩
    simp

theorem index_forget : (forget (R := R)).range.index = (squares R).index ^ 3 := by
  have hf : Function.Surjective (dets (R := R)) := fun u => ⟨step u,dets_step _⟩
  rw [← Subgroup.index_comap_of_surjective _ project_surjective, comap_forget,
    Subgroup.index_comap_of_surjective _ hf, Subgroup.index_pi]
  simp

def fromRoots (u : Fin 3 → Roots R) : (forget (R := R)).ker :=
  ⟨stripDet (center (R := R) (fun i => (u i).val)) (by
      funext i
      rw [dets_center_units]
      exact (u i).property),
    by change project (liftFour _) = 1; rw [lift_stripDet,project_center]⟩

theorem fromRoots_bijective : Function.Bijective (fromRoots (R := R)) := by
  constructor
  · intro u v h
    have e := congrArg (fun g => liftFour (Subtype.val g)) h
    change center (R := R) (fun i => (u i).val) = center (fun i => (v i).val) at e
    exact funext fun i => Subtype.ext (congrFun (center_injective e) i)
  · rintro ⟨b,hb⟩
    obtain ⟨u,hu⟩ := center_ker (g := liftFour b) hb
    have he : ∀ i, u i ^ 2 = 1 := by
      intro i
      rw [← dets_center_units, hu, dets_liftFour, Pi.one_apply]
    exact ⟨fun i => ⟨u i,he i⟩,Subtype.ext (liftFour_injective hu)⟩

theorem cardinal_ker : Nat.card (forget (R := R)).ker = Nat.card (Roots R) ^ 3 := by
  rw [← Nat.card_eq_of_bijective _ fromRoots_bijective,Nat.card_fun,Nat.card_fin]

theorem index_principal (B : Subgroup (Four R)) [B.Normal] (hB : B ⊓ forget.ker = ⊥) :
    Nat.card (Roots R) ^ 3 * (B.map forget).index = B.index * (squares R).index ^ 3 := by
  have hc := B.relIndex_mul_card forget.ker
  rw [hB,Subgroup.card_bot,mul_one,cardinal_ker] at hc
  rw [Subgroup.index_map,index_forget,← mul_assoc,← hc,← Subgroup.relIndex_sup_left,
    Subgroup.relIndex_mul_index le_sup_left]

end TwoMarked.Covolume
