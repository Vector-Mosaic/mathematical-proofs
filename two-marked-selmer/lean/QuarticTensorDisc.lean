import QuarticTensorDiscRegular

/-!
# The common discriminant on every tensor

Join a regular tensor to the required tensor by a pencil. Multiply the
discriminant identity by the open-locus test before evaluating the
parameter. The resulting polynomial vanishes identically. The test is
nonzero at the regular endpoint, so it cancels in the polynomial ring.
This argument reaches all degenerate tensors too.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Matrix
open Polynomial hiding eval

variable {K : Type} [Field K]

/-- The label in a one-parameter family. The small denominators are
fixed constants in the coefficient field. -/
def pencilLabel (B : Mat K[X]) : Data K[X] :=
  let p := (gram B).charpoly
  let a := -(p.coeff 3) * C (2:K)⁻¹
  let r := (a^2 - p.coeff 2) * C (6:K)⁻¹
  let b := (2*a*r - p.coeff 1) * C (4:K)⁻¹
  (a,b,r,(B.det-r) * C (2:K)⁻¹)

theorem pencilLabel_eval (B : Mat K[X]) (t : K) :
    label ((evalRingHom t).mapMatrix B) = ((pencilLabel B).1.eval t,
      (pencilLabel B).2.1.eval t, (pencilLabel B).2.2.1.eval t, (pencilLabel B).2.2.2.eval t) := by
  rw [label, ← map_gram, ← RingHom.map_det, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  simp [pencilLabel, recover, Polynomial.coeff_map, div_eq_mul_inv]

def pencilDelta (B : Mat K[X]) : K[X] :=
  let d := pencilLabel B
  let a := d.1
  let b := d.2.1
  let r := d.2.2.1
  let s := d.2.2.2
  let h := -r-s
  (⟨a,0,b,r*s + r*h + s*h,-(r*s*h)⟩ : WeierstrassCurve K[X]).Δ

theorem pencilDelta_eval (B : Mat K[X]) (t : K) {a b r s : K}
    (h : label ((evalRingHom t).mapMatrix B) = (a,b,r,s)) :
    (pencilDelta B).eval t = (weier a b r s).Δ := by
  rw [pencilLabel_eval] at h
  cases h
  unfold pencilDelta
  change (evalRingHom t) (WeierstrassCurve.Δ _) = _
  rw [← WeierstrassCurve.map_Δ]
  congr 1
  ext <;> simp [weier]

variable [CharZero K]

theorem weighted_disc (B : Mat K) {a b r s : K} (h : label B = (a,b,r,s)) (i : Fin 4) :
    (disc (quarticOf B i) - 256*(weier a b r s).Δ) * ((weier a b r s).Δ * B.det) = 0 := by
  by_cases hd : (weier a b r s).Δ = 0
  · rw [hd, zero_mul, mul_zero]
  by_cases hb : B.det = 0
  · rw [hb, mul_zero, mul_zero]
  rw [det_of_label h] at hb
  rw [disc_quarticOf_regular h hd hb, sub_self, zero_mul]

theorem pencil_disc (B : Mat K[X]) (i : Fin 4) (hr : pencilDelta B * B.det ≠ 0) :
    disc (quarticOf B i) = 256 * pencilDelta B := by
  suffices h : (disc (quarticOf B i) - 256 * pencilDelta B) *
      (pencilDelta B * B.det) = 0 from sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hr)
  apply Polynomial.funext
  intro t
  let φ := evalRingHom t
  obtain ⟨a,b,r,s,h⟩ : ∃ a b r s, label (φ.mapMatrix B) = (a,b,r,s) := by
    exact ⟨_,_,_,_,rfl⟩
  rw [Polynomial.eval_zero]
  change φ _ = 0
  have hd : φ (pencilDelta B) = (weier a b r s).Δ := pencilDelta_eval B t h
  rw [map_mul, map_sub, map_mul, map_ofNat, map_disc, map_quarticOf, map_mul, hd,
    RingHom.map_det]
  exact weighted_disc _ h i

theorem disc_quarticOf {B : Mat K} {a b r s : K}
    (h : label B = (a,b,r,s)) (i : Fin 4) :
    disc (quarticOf B i) = 256 * (weier a b r s).Δ := by
  let A := B0 (0:K) 0 0 1
  let M : Mat K[X] := Matrix.of fun j k => C (A j k) + X * C (B j k - A j k)
  have h0 : (evalRingHom (0:K)).mapMatrix M = A := by ext; simp [M]
  have h1 : (evalRingHom (1:K)).mapMatrix M = B := by ext; simp [M]
  have hr : pencilDelta M * M.det ≠ 0 := by
    intro hz
    have hA : label ((evalRingHom (0:K)).mapMatrix M) = (0,0,0,1) := by
      rw [h0]
      exact label_B0 _ _ _ _
    have he := congrArg (evalRingHom (0:K)) hz
    have hd : evalRingHom (0:K) (pencilDelta M) = (weier 0 0 0 (1:K)).Δ :=
      pencilDelta_eval M 0 hA
    rw [map_mul, hd, RingHom.map_det, h0, map_zero] at he
    unfold A at he
    rw [det_B0] at he
    norm_num [weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈] at he
  have he := congrArg (evalRingHom (1:K)) (pencil_disc M i hr)
  have hd : evalRingHom (1:K) (pencilDelta M) = (weier a b r s).Δ :=
    pencilDelta_eval M 1 (h1 ▸ h)
  rwa [map_disc, map_quarticOf, h1, map_mul, map_ofNat, hd] at he

theorem disc_quarticOf_eq (B : Mat K) (i j : Fin 4) :
    disc (quarticOf B i) = disc (quarticOf B j) := by
  have h : label B = ((label B).1,(label B).2.1,(label B).2.2.1,(label B).2.2.2) := rfl
  rw [disc_quarticOf h, disc_quarticOf h]

end TwoMarked.QuarticGap

#print axioms TwoMarked.QuarticGap.disc_quarticOf

