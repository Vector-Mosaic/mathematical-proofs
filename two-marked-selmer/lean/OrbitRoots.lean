import OrbitChange
import QuarticTensorSection

/-! Projective quartic roots, transported in row coordinates. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap

variable {K L : Type} [Field K] [Field L]

def HasRoot (B : Mat K) (i : Fin 4) : Prop :=
  ∃ v : Fin 2 → K, v ≠ 0 ∧ eval (quarticOf B i) (v 0) (v 1) = 0

def Irreducible (B : Mat K) : Prop := ∀ i, ¬ HasRoot B i

theorem HasRoot.map {B : Mat K} {i : Fin 4} (f : K →+* L) (h : HasRoot B i) :
    HasRoot (f.mapMatrix B) i := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨fun j => f (v j),?_,?_⟩
  · intro hh
    exact hv (funext fun j => (map_eq_zero f).mp (congrFun hh j))
  rw [← map_quarticOf]
  simpa only [Q.map, eval, map_add, map_mul, map_pow, map_zero] using congrArg f he

theorem row_nonzero {v : Fin 2 → K} (hv : v ≠ 0) (g : G' K) (i : Fin 4) :
    v ᵥ* g.val i ≠ 0 := by
  intro h
  apply hv
  have he := congrArg (fun w => w ᵥ* (g.val i)⁻¹) h
  simpa only [vecMul_vecMul,Matrix.mul_nonsing_inv _ (g.isUnit_det i),
    vecMul_one,zero_vecMul] using he

theorem row_root {B : Mat K} {i : Fin 4} {v : Fin 2 → K} {g : G' K}
    (h : eval (quarticOf (g • B) i) (v 0) (v 1) = 0) :
    eval (quarticOf B i) ((v ᵥ* g.val i) 0) ((v ᵥ* g.val i) 1) = 0 := by
  have hh := transforms_quarticOf g.val B g.property i (v 0) (v 1)
  rw [G'.smul_def] at h
  rw [h,mul_zero] at hh
  simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,mul_comm] using hh

theorem HasRoot.pull {B : Mat K} {i : Fin 4} {g : G K} (h : HasRoot (g • B) i) :
    HasRoot B i := by
  obtain ⟨f,rfl⟩ := project_surjective g
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v ᵥ* f.val i,row_nonzero hv f i,row_root (g := f) he⟩

theorem HasRoot.smul {B : Mat K} {i : Fin 4} (h : HasRoot B i) (g : G K) :
    HasRoot (g • B) i := HasRoot.pull (g := g⁻¹) (by rwa [inv_smul_smul])

end TwoMarked.Orbit
