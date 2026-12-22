import OrbitCover
import OrbitPencil

/-! Points, scalar changes, and field changes on the first quartic. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit.Cover
open QuarticGap

variable {K L : Type} [Field K] [Field L] {B : Mat K} {p : Raw K}

theorem soluble_iff_valid : LocalLift.Soluble B ↔ ∃ p : Raw K, valid B p := by
  constructor
  · rintro ⟨x,y,h,z,hz⟩
    refine ⟨⟨![x,y],z⟩,?_,by rw [sq]; exact hz⟩
    intro he
    exact h.elim (fun h₀ => h₀ (congrFun he 0)) (fun h₁ => h₁ (congrFun he 1))
  · rintro ⟨p,h,he⟩
    refine ⟨p.row 0,p.row 1,?_,p.value,by rw [← sq]; exact he⟩
    by_contra! hh
    exact h (funext fun i => by fin_cases i; exact hh.1; exact hh.2)

theorem valid.scale_by (h : valid B p) {t : K} (ht : t ≠ 0) : valid B (scale t p) := by
  constructor
  · exact smul_ne_zero ht h.1
  simp only [scale,Pi.smul_apply,smul_eq_mul,eval_rescale,h.2]
  ring

theorem valid.pull_by {g : G' K} (h : valid (g • B) p) :
    valid B (pull (g.val 0) p) := by
  refine ⟨row_nonzero h.1 g 0,?_⟩
  have he := transforms_quarticOf g.val B g.property 0 (p.row 0) (p.row 1)
  change _ = _ * eval (firstQuartic (g • B)) _ _ at he
  rw [h.2] at he
  change eval (quarticOf B 0) _ _ = _
  simpa only [pull,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_pow,mul_comm] using he

theorem valid.change_iff (φ : K →+* L) :
    valid (φ.mapMatrix B) (change φ p) ↔ valid B p := by
  have h0 : (change φ p).row = 0 ↔ p.row = 0 := by
    simp only [funext_iff,change,Pi.zero_apply,map_eq_zero]
  rw [valid,valid,← map_firstQuartic]
  apply and_congr (not_congr h0)
  refine Iff.trans ?_ (φ.injective.eq_iff (a := eval (firstQuartic B) (p.row 0) (p.row 1)))
  simp only [change,eval,map_add,map_mul,map_pow,Q.map]

end TwoMarked.Orbit.Cover
