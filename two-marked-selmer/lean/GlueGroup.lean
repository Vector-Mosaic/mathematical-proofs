import OrbitCompose

/-!
# The four-factor group and its image

The lifted group G' consists of four matrices whose determinants multiply
to one. We take the effective group G to be the permutation image on tensors.
This avoids carrying stabilizers contributed by the central scalars.
-/

open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
variable {K L : Type} [CommRing K] [CommRing L]

theorem factor_eq_prod (g : Fin 4 → Small K) : factor g = ∏ i, (g i).det := by
  rw [Fin.prod_univ_four, factor, mul_assoc ((g 0).det * (g 1).det)]

/-- A lift of a group transformation. -/
@[ext] structure G' (K : Type) [CommRing K] where
  val : Fin 4 → Small K
  property : factor val = 1

namespace G'

theorem isUnit_det (g : G' K) (i : Fin 4) : IsUnit (g.val i).det := by
  have h : IsUnit (∏ j, (g.val j).det) := by rw [← factor_eq_prod, g.property]; exact isUnit_one
  exact IsUnit.prod_univ_iff.mp h i

theorem inv_val_mul (g : G' K) : g.val⁻¹ * g.val = 1 := by
  funext i
  exact Matrix.nonsing_inv_mul _ (g.isUnit_det i)

instance : Group (G' K) where
  one := ⟨1, factor_one⟩
  mul g h := ⟨g.val * h.val, by rw [factor_mul, g.property, h.property, one_mul]⟩
  inv g := ⟨g.val⁻¹, by
    have h := congrArg factor g.inv_val_mul
    rwa [factor_mul, g.property, mul_one, factor_one] at h⟩
  one_mul g := G'.ext (one_mul g.val)
  mul_one g := G'.ext (mul_one g.val)
  mul_assoc g h k := G'.ext (mul_assoc g.val h.val k.val)
  inv_mul_cancel g := G'.ext g.inv_val_mul

@[simp] theorem val_one : (1 : G' K).val = 1 := rfl
@[simp] theorem val_mul (g h : G' K) : (g*h).val = g.val * h.val := rfl
@[simp] theorem val_inv (g : G' K) : g⁻¹.val = g.val⁻¹ := rfl

instance : MulAction (G' K) (Mat K) where
  smul g B := transform g.val B
  one_smul B := transform_one B
  mul_smul g h B := transform_mul g.val h.val B

theorem smul_def (g : G' K) (B : Mat K) : g • B = transform g.val B := rfl

/-- Change rings on lifts. -/
def map (f : K →+* L) : G' K →* G' L where
  toFun g := ⟨fun i => f.mapMatrix (g.val i), by
    simpa only [factor, map_mul, RingHom.map_det, map_one] using congrArg f g.property⟩
  map_one' := by ext1; funext i; exact map_one f.mapMatrix
  map_mul' g h := by ext1; funext i; exact map_mul f.mapMatrix _ _

@[simp] theorem val_map (f : K →+* L) (g : G' K) (i : Fin 4) :
    (map f g).val i = f.mapMatrix (g.val i) := rfl

theorem map_smul (f : K →+* L) (g : G' K) (B : Mat K) :
    f.mapMatrix (g • B) = map f g • f.mapMatrix B := by
  have hp (A C : Small K) : f.mapMatrix (pair A C) =
      pair (f.mapMatrix A) (f.mapMatrix C) := by
    ext i j
    exact map_mul f _ _
  have ht (M : Mat K) : f.mapMatrix Mᵀ = (f.mapMatrix M)ᵀ := rfl
  simp only [smul_def, transform, map_mul, ht, hp, val_map]

end G'

def actionHom (K : Type) [CommRing K] : G' K →* Equiv.Perm (Mat K) :=
  MulAction.toPermHom _ _

/-- The effective group on the tensor representation. -/
abbrev G (K : Type) [CommRing K] := ↥(actionHom K).range

def project : G' K →* G K := (actionHom K).rangeRestrict

theorem project_surjective : Function.Surjective (project (K := K)) :=
  (actionHom K).rangeRestrict_surjective

@[simp] theorem project_smul (g : G' K) (B : Mat K) : project g • B = g • B := rfl

theorem project_eq_one_iff (g : G' K) : project g = 1 ↔ ∀ B, transform g.val B = B := by
  constructor
  · intro h B
    exact congrArg (fun x : G K => x • B) h
  · intro h
    apply Subtype.ext
    exact Equiv.ext h

end TwoMarked.Orbit
