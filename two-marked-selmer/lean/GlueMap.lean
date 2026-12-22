import GlueGroup
import OrbitKernel

/-! # Change of coefficients in the effective group -/

open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
variable {K L F : Type} [CommRing K] [CommRing L] [CommRing F]

theorem project_ker (g : G' K) :
    project g = 1 ↔ ∃ c : Fin 4 → K, ∏ i, c i = 1 ∧
      ∀ i, g.val i = c i • (1 : Small K) :=
  (project_eq_one_iff g).trans (transform_trivial_iff _)

theorem project_eq (g h : G' K) :
    project g = project h ↔ ∃ c : Fin 4 → K, ∏ i, c i = 1 ∧
      ∀ i, g.val i = c i • h.val i := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, project_ker]
  refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun i => ?_
  change g.val i * (h.val i)⁻¹ = c i • (1 : Small K) ↔ _
  constructor
  · intro e
    have he := congrArg (· * h.val i) e
    rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (h.isUnit_det i), Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at he
  · intro e
    rw [e, Matrix.smul_mul, Matrix.mul_nonsing_inv _ (h.isUnit_det i)]

namespace G

def repr (g : G K) : G' K := (project_surjective g).choose

@[simp] theorem project_repr (g : G K) : project (repr g) = g :=
  (project_surjective g).choose_spec

theorem congr_map (f : K →+* L) {g h : G' K} (hh : project g = project h) :
    project (G'.map f g) = project (G'.map f h) := by
  obtain ⟨c,hc,he⟩ := (project_eq _ _).mp hh
  apply (project_eq _ _).mpr
  refine ⟨fun i => f (c i), ?_, ?_⟩
  · rw [← map_prod, hc, map_one]
  · intro i
    rw [G'.val_map, G'.val_map, he]
    ext r s
    exact map_mul f _ _

/-- Every ring homomorphism preserves the scalar kernel. -/
def map (f : K →+* L) : G K →* G L where
  toFun g := project (G'.map f (repr g))
  map_one' := by
    have h := congr_map f (g := repr 1) (h := 1) (by simp)
    simpa only [map_one] using h
  map_mul' g h := by
    have he := congr_map f (g := repr (g*h)) (h := repr g * repr h) (by simp)
    simpa only [map_mul] using he

@[simp] theorem map_project (f : K →+* L) (g : G' K) :
    map f (project g) = project (G'.map f g) :=
  congr_map f (project_repr _)

@[simp] theorem map_map (f : K →+* L) (h : L →+* F) (g : G K) :
    map h (map f g) = map (h.comp f) g := by
  obtain ⟨g,rfl⟩ := project_surjective g
  simp only [map_project]
  apply congrArg project
  exact G'.ext rfl

@[simp] theorem map_id (g : G K) : map (RingHom.id K) g = g := by
  obtain ⟨g,rfl⟩ := project_surjective g
  rw [map_project]
  exact congrArg project (G'.ext rfl)

theorem map_smul (f : K →+* L) (g : G K) (B : Mat K) :
    f.mapMatrix (g • B) = map f g • f.mapMatrix B := by
  obtain ⟨g,rfl⟩ := project_surjective g
  rw [map_project, project_smul, project_smul, G'.map_smul]

theorem map_injective (f : K →+* L) (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro g h e
  apply Subtype.ext
  apply Equiv.ext
  intro B
  change g • B = h • B
  have he : f.mapMatrix (g • B) = f.mapMatrix (h • B) := by rw [map_smul,e,map_smul]
  ext i j
  exact hf (congrArg (fun M : Mat L => M i j) he)

end G
end TwoMarked.Orbit
