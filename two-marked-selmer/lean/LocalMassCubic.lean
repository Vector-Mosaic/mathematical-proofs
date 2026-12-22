import Mathlib

/-! Two-torsion on a smooth Weierstrass model in characteristic zero.
The abscissas of nonzero two-torsion are precisely the roots of the
completed cubic. Given one root, its discriminant distinguishes one
from three roots, over the base field itself. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalMass
open WeierstrassCurve

variable {K : Type} [Field K]

/-- Coefficients of a cubic of leading coefficient four. -/
abbrev Coeff (K : Type) := K × K × K

def coeff (W : WeierstrassCurve K) : Coeff K := (W.b₂,2*W.b₄,W.b₆)

def poly (C : Coeff K) (x : K) := 4*x^3 + C.1*x^2 + C.2.1*x + C.2.2

def disc (C : Coeff K) := (⟨4,C.1,C.2.1,C.2.2⟩ : Cubic K).discr

def slope (C : Coeff K) (t : K) := 12*t^2 + 2*C.1*t + C.2.1

def quad (C : Coeff K) (t : K) := 12*t + C.1

lemma disc_translate {C : Coeff K} {t : K} (ht : poly C t = 0) :
    disc C = (slope C t)^2 * ((quad C t)^2 - 16*slope C t) := by
  rcases C with ⟨c,d,e⟩
  simp only [poly] at ht
  rw [show e = -(4*t^3 + c*t^2 + d*t) from eq_neg_of_add_eq_zero_right ht]
  simp only [disc,Cubic.discr,slope,quad]
  ring

variable [CharZero K]

lemma roots_finite (C : Coeff K) : {x : K | poly C x = 0}.Finite := by
  let P := (⟨4,C.1,C.2.1,C.2.2⟩ : Cubic K)
  have hn := P.ne_zero_of_a_ne_zero (show (4:K) ≠ 0 by norm_num)
  simpa [poly,Polynomial.IsRoot,P,Cubic.toPoly] using Polynomial.finite_setOfPred_isRoot hn

omit [CharZero K] in
lemma square_factor {v D : K} (hv : v ≠ 0) :
    IsSquare (v^2 * D) ↔ IsSquare D := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z/v,?_⟩
    field_simp
    linear_combination hz
  · rintro ⟨z,rfl⟩
    exact ⟨v*z,by ring⟩

theorem card_roots {C : Coeff K} (hd : disc C ≠ 0) :
    {x : K | poly C x = 0}.ncard =
      if ∃ t, poly C t = 0 then if IsSquare (disc C) then 3 else 1 else 0 := by
  split
  case isFalse h =>
    rw [show {x : K | poly C x = 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩,Set.ncard_empty]
  rename_i h
  obtain ⟨t,ht⟩ := h
  let v := slope C t
  let u := quad C t
  let D := u^2 - 16*v
  have he : disc C = v^2 * D := disc_translate ht
  rw [he] at hd ⊢
  have hv : v ≠ 0 := fun hv' => hd (by rw [hv'];ring)
  have hD : D ≠ 0 := right_ne_zero_of_mul hd
  rw [square_factor hv]
  have hr (x : K) : poly C x = 0 ↔ x = t ∨ (8*(x-t)+u)^2 = D := by
    have hx : 16 * poly C x = (x-t)*((8*(x-t)+u)^2-D) := by
      dsimp [D,u,v,slope,quad,poly]
      unfold poly at ht
      linear_combination 16*ht
    rw [← mul_eq_zero_iff_left (show (16 : K) ≠ 0 by norm_num),hx,mul_eq_zero,
      sub_eq_zero,sub_eq_zero]
  split
  · rename_i hDsq
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq D).mp hDsq
    let f := fun s => t + (s-u)/8
    have hf (x s : K) : 8*(x-t)+u = s ↔ x = f s := by
      unfold f
      constructor
      · intro h
        linear_combination h / 8
      · intro h
        linear_combination 8*h
    have hne (s : K) (hs : D = s^2) : t ≠ f s := by
      intro h
      have e : u = s := by simpa using (hf t s).mpr h
      rw [←e] at hs
      apply hv
      unfold D at hs
      linear_combination -hs / 16
    refine Set.ncard_eq_three.mpr ⟨t,f z,f (-z),hne _ hz,hne _ (by rw [neg_sq,hz]),?_,?_⟩
    · intro h
      have e : z = -z := ((hf (f z) z).mpr rfl).symm.trans ((hf (f z) (-z)).mpr h)
      have ez : z = 0 := by linear_combination e / 2
      exact hD (by rw [hz,ez];ring)
    · ext x
      simp only [Set.mem_ofPred_eq,hr,hz,sq_eq_sq_iff_eq_or_eq_neg,hf,
        Set.mem_insert_iff,Set.mem_singleton_iff]
  · rename_i hns
    rw [show {x : K | poly C x = 0} = {t} by
      ext x
      simp only [Set.mem_ofPred_eq,hr,Set.mem_singleton_iff]
      exact or_iff_left (fun h => hns ((isSquare_iff_exists_sq D).mpr ⟨_,h.symm⟩)),
      Set.ncard_singleton]

variable [DecidableEq K]

def order (W : WeierstrassCurve K) := Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2)

lemma order_eq (W : WeierstrassCurve K) (hd : W.Δ ≠ 0) :
    order W = {x : K | poly (coeff W) x = 0}.ncard + 1 := by
  let T := Submodule.torsionBy ℤ W.toAffine.Point 2
  let y (x : K) := -(W.a₁*x + W.a₃) / 2
  let f (xy : K × K) := ∃ h : W.toAffine.Nonsingular xy.1 xy.2,
    Affine.Point.some _ _ h ∈ T
  have hf (xy : K × K) : f xy ↔ poly (coeff W) xy.1 = 0 ∧ xy.2 = y xy.1 := by
    rcases xy with ⟨x,z⟩
    have hi (h : W.toAffine.Nonsingular x z) :
        Affine.Point.some _ _ h ∈ T ↔ z = y x := by
      rw [Submodule.mem_torsionBy_iff, two_smul, ← eq_neg_iff_add_eq_zero,
        Affine.Point.neg_some,Affine.Point.some.injEq]
      simp only [true_and,Affine.negY,y,WeierstrassCurve.toAffine]
      constructor
      · intro h'
        linear_combination h' / 2
      · intro h'
        linear_combination 2 * h'
    simp only [f,hi,exists_prop,← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hd,
      Affine.equation_iff']
    have hrel : z = y x →
        z^2 + W.a₁*x*z + W.a₃*z - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) =
        -poly (coeff W) x / 4 := by
      rintro rfl
      simp only [poly,coeff,y,b₂,b₄,b₆]
      ring
    constructor
    · rintro ⟨h,hz⟩
      refine ⟨?_,hz⟩
      linear_combination 4 * hrel hz - 4 * h
    · rintro ⟨h,hz⟩
      refine ⟨?_,hz⟩
      rw [hrel hz,h];ring
  let e : {xy : K × K // f xy} ≃ {x : K | poly (coeff W) x = 0} :=
    { toFun := fun z => ⟨z.val.1,((hf _).mp z.property).1⟩
      invFun := fun x => ⟨(x.val,y x.val),(hf _).mpr ⟨x.property,rfl⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((hf _).mp z.property).2.symm)
      right_inv := fun _ => rfl }
  have he := Affine.nonsingularPointEquivSubtype (W' := W.toAffine)
    (p := fun P => P ∈ T) T.zero_mem
  change Nat.card T = _
  rw [Nat.card_congr he]
  change Nat.card (Option {xy : K × K // f xy}) = _
  have : Finite {x : K | poly (coeff W) x = 0} := (roots_finite _).to_subtype
  have : Finite {xy : K × K // f xy} := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite {xy : K × K // f xy}
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,
    Nat.card_congr e,Nat.card_coe_set_eq]

theorem order_classify (W : WeierstrassCurve K) (hd : W.Δ ≠ 0) :
    order W =
      (if ∃ t, poly (coeff W) t = 0 then if IsSquare (disc (coeff W)) then 3 else 1 else 0) + 1 := by
  have h : disc (coeff W) = 16 * W.Δ := W.twoTorsionPolynomial_discr
  rw [order_eq W hd,card_roots (by rw [h]; exact mul_ne_zero (by norm_num) hd)]

end TwoMarked.LocalMass
#print axioms TwoMarked.LocalMass.order_classify
