import GlueMap

/-!
# Determinant and scalar coordinates

Over a commutative ring the lifted group is SL₂(R)^4 times three units
as a set. Its central scalar kernel is also three units.
-/

noncomputable section
open Matrix TwoMarked.Orbit
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable {R S : Type} [CommRing R] [CommRing S]
abbrev Units3 (R : Type) [CommRing R] := Fin 3 → Rˣ

def expand : Units3 R →* (Fin 4 → Rˣ) where
  toFun u := ![u 0, u 1, u 2, (u 0 * u 1 * u 2)⁻¹]
  map_one' := by funext i; fin_cases i <;> simp
  map_mul' u v := by funext i; fin_cases i <;> simp; ac_rfl

theorem expand_castSucc (u : Units3 R) (i : Fin 3) : expand u i.castSucc = u i := by
  fin_cases i <;> rfl

theorem prod_expand (u : Units3 R) : ∏ i, (expand u i : R) = 1 := by
  rw [Fin.prod_univ_four]
  exact Units.mul_inv (u 0 * u 1 * u 2)

theorem determined {f g : Fin 4 → R} (hf : ∏ i, f i = 1) (hg : ∏ i, g i = 1)
    (he : ∀ i : Fin 3, f i.castSucc = g i.castSucc) : f = g := by
  have e0 : f 0 = g 0 := he 0
  have e1 : f 1 = g 1 := he 1
  have e2 : f 2 = g 2 := he 2
  rw [Fin.prod_univ_four, e0, e1, e2] at hf
  rw [Fin.prod_univ_four] at hg
  have e3 : f 3 = g 3 := by
    calc
      _ = f 3 * (g 0 * g 1 * g 2 * g 3) := by rw [hg, mul_one]
      _ = (g 0 * g 1 * g 2 * f 3) * g 3 := by ac_rfl
      _ = _ := by rw [hf, one_mul]
  funext i
  fin_cases i <;> assumption

def dets : G' R →* Units3 R where
  toFun g i := (g.isUnit_det i.castSucc).unit
  map_one' := by funext i; apply Units.ext; exact det_one
  map_mul' g h := by funext i; apply Units.ext; exact det_mul _ _

theorem dets_apply (g : G' R) (i : Fin 3) : (dets g i : R) = (g.val i.castSucc).det := rfl

theorem expand_dets (g : G' R) (i : Fin 4) : (expand (dets g) i : R) = (g.val i).det := by
  refine congrFun (determined (prod_expand (dets g)) (g := fun i => (g.val i).det)
    ((factor_eq_prod _).symm.trans g.property) ?_) i
  intro j
  rw [expand_castSucc, dets_apply]

def diag (a : R) : Orbit.Small R := !![a,0;0,1]

@[simp] theorem diag_det (a : R) : (diag a).det = a := by simp [diag]

theorem diag_mul (a b : R) : diag (a*b) = diag a * diag b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem diag_one : diag (1 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

def step : Units3 R →* G' R where
  toFun u := ⟨fun i => diag (expand u i : R), by
    rw [factor_eq_prod]
    simp only [diag_det]
    exact prod_expand _⟩
  map_one' := by
    ext1
    funext i
    change diag (expand (1 : Units3 R) i : R) = 1
    rw [map_one, Pi.one_apply, Units.val_one, diag_one]
  map_mul' u v := by
    ext1
    funext i
    change diag (expand (u*v) i : R) = diag (expand u i : R) * diag (expand v i : R)
    rw [map_mul, Pi.mul_apply, Units.val_mul, diag_mul]

@[simp] theorem step_val (u : Units3 R) (i : Fin 4) :
    (step u).val i = diag (expand u i : R) := rfl

@[simp] theorem dets_step (u : Units3 R) : dets (step u) = u := by
  funext i
  apply Units.ext
  rw [dets_apply, step_val, diag_det, expand_castSucc]

def liftFour : (Fin 4 → SL(2,R)) →* G' R where
  toFun g := ⟨fun i => (g i).1, by
    rw [factor_eq_prod]
    exact Finset.prod_eq_one fun i _ => (g i).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem liftFour_val (g : Fin 4 → SL(2,R)) (i : Fin 4) :
    (liftFour g).val i = (g i).1 := rfl

@[simp] theorem dets_liftFour (g : Fin 4 → SL(2,R)) : dets (liftFour g) = 1 := by
  funext i
  apply Units.ext
  exact (g i.castSucc).property

theorem liftFour_injective : Function.Injective (liftFour (R := R)) := by
  intro g h he
  funext i
  exact Subtype.ext (congrArg (fun x : G' R => x.val i) he)

def stripDet (g : G' R) (hg : dets g = 1) (i : Fin 4) : SL(2,R) :=
  ⟨g.val i, by rw [← expand_dets g, hg, map_one, Pi.one_apply, Units.val_one]⟩

@[simp] theorem lift_stripDet (g : G' R) (hg : dets g = 1) :
    liftFour (stripDet g hg) = g := rfl

def split : Units3 R × (Fin 4 → SL(2,R)) ≃ G' R where
  toFun u := step u.1 * liftFour u.2
  invFun g := (dets g, stripDet ((step (dets g))⁻¹ * g) (by simp))
  left_inv u := by
    apply Prod.ext
    · simp
    · apply liftFour_injective
      simp
  right_inv g := by simp

@[simp] theorem split_apply (u : Units3 R) (b : Fin 4 → SL(2,R)) :
    split (u,b) = step u * liftFour b := rfl

end TwoMarked.Covolume
