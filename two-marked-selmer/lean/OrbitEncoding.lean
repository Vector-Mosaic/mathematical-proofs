import OrbitValidity

/-! The distinguished double cover is precisely the affine Weierstrass
curve together with infinity, in weighted coordinates. -/
open WeierstrassCurve.Affine
noncomputable section
namespace TwoMarked.Orbit.Cover
open QuarticGap
variable {K : Type} [Field K] {a b r s : K}

def encode : (weier a b r s).toAffine.Point → Raw K
  | .zero => ⟨![0,1],0⟩
  | .some x y _ => ⟨![1,x],2*y+a*x+b⟩

theorem first_B0 (a b r s : K) :
    firstQuartic (B0 a b r s) = cubicForm a b r s := quarticOf_B0 a b r s 0

theorem encode_valid (P : (weier a b r s).toAffine.Point) :
    valid (B0 a b r s) (encode P) := by
  unfold valid
  rw [first_B0]
  rcases P with _|⟨x,y,h⟩
  · exact ⟨fun h => one_ne_zero (α := K) (congrFun h 1),by simp [encode,eval,cubicForm]⟩
  · refine ⟨fun h => one_ne_zero (α := K) (congrFun h 0),?_⟩
    change eval (cubicForm a b r s) 1 x = (2*y+a*x+b)^2
    rw [eval_cubicForm]
    have he := (equation_iff_curve a b r s x y).mp h.1
    unfold curve at he
    linear_combination -4*he

variable [CharZero K]

theorem encode_unique {P Q : (weier a b r s).toAffine.Point}
    (h : equiv (encode P) (encode Q)) : P = Q := by
  obtain ⟨t,ht,he⟩ := h
  have h0 := congrArg (fun z : Raw K => z.row 0) he
  have h1 := congrArg (fun z : Raw K => z.row 1) he
  have hw := congrArg Raw.value he
  rcases P with _|⟨x,y,hxy⟩ <;> rcases Q with _|⟨u,v,huv⟩
  · rfl
  · simp [encode,scale] at h0
    exact False.elim (ht h0.symm)
  · simp [encode,scale] at h0
  · simp [encode,scale] at h0
    subst t
    simp [encode,scale] at h1 hw
    subst u
    have hh : y = v := by linear_combination hw/2
    subst v
    rfl

theorem decode_exists (hd : (weier a b r s).Δ ≠ 0) {p : Raw K}
    (h : valid (B0 a b r s) p) :
    ∃ P : (weier a b r s).toAffine.Point, equiv p (encode P) := by
  by_cases hz : p.row 0 = 0
  · have h1 : p.row 1 ≠ 0 := fun h1 => h.1 (funext fun i => by fin_cases i; exact hz; exact h1)
    have he := h.2
    simp [first_B0,eval,cubicForm,hz] at he
    refine ⟨.zero,p.row 1,h1,raw_ext ?_ ?_⟩
    · funext i
      fin_cases i <;> simp [scale,encode,hz]
    simpa [scale,encode] using he.symm
  let q := scale (p.row 0)⁻¹ p
  have hq : q.row 0 = 1 := inv_mul_cancel₀ hz
  have hv : valid (B0 a b r s) q := h.scale_by (inv_ne_zero hz)
  have he := hv.2
  rw [first_B0,hq,eval_cubicForm] at he
  let x := q.row 1
  let y := (q.value-a*x-b)/2
  have hxy : (weier a b r s).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation_iff_curve,curve]
    dsimp [x,y]
    linear_combination -he/4
  have hn : q = encode (Point.some x y hxy) := by
    apply raw_ext
    · funext i
      fin_cases i;exact hq;rfl
    change q.value = 2*y+a*x+b
    unfold y
    ring
  exact ⟨.some x y hxy, equiv.symm ⟨_,inv_ne_zero hz,hn.symm⟩⟩

end TwoMarked.Orbit.Cover
