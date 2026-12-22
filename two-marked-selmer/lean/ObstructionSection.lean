import ObstructionBranch
import ObstructionSlot

/-!
# Explicit point-section cocycle

Take the half U and write T=σU−U. The first row test recovers T, including
when σU=U. This works for every normalization defined over the ground
field and does not require a classification of automorphisms of the curve.
-/

noncomputable section
open TwoMarked.Orbit (Mat G G' project transform factor B0 CQ weier inclusion)
open WeierstrassCurve.Affine
open scoped Classical
namespace TwoMarked.Obstruction.Transport
variable {K L : Type} [Field K] [Field L]

def mapTuple (f : K →+* L) (P : Fin 4 → Orbit.Small K) : Fin 4 → Orbit.Small L :=
  fun i => f.mapMatrix (P i)

theorem map_factor (f : K →+* L) (P : Fin 4 → Orbit.Small K) :
    factor (mapTuple f P) = f (factor P) := by
  simp [factor,mapTuple,RingHom.map_det]

theorem map_transform (f : K →+* L) (P : Fin 4 → Orbit.Small K) (X : Mat K) :
    f.mapMatrix (transform P X) = transform (mapTuple f P) (f.mapMatrix X) := by
  have hp (A C : Orbit.Small K) : f.mapMatrix (Orbit.pair A C) =
      Orbit.pair (f.mapMatrix A) (f.mapMatrix C) := by
    ext i j
    exact map_mul f _ _
  have ht (M : Mat K) : f.mapMatrix M.transpose = (f.mapMatrix M).transpose := rfl
  simp only [transform,mapTuple,map_mul,ht,hp]

theorem map_CQ (f : K →+* L) (a r s x y : K) :
    f.mapMatrix (CQ a r s x y) = CQ (f a) (f r) (f s) (f x) (f y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CQ]

theorem map_shift (f : K →+* L) (u D T : K) :
    f.mapMatrix (shift u D T) = shift (f u) (f D) (f T) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift]

theorem fixes {g : G' K} {X : Mat K} {f : K →+* K}
    (hf : f.mapMatrix X = X) (hf' : f.mapMatrix (g • X) = g • X) :
    project (g⁻¹ * G'.map f g) • X = X := by
  rw [G'.map_smul f g X,hf] at hf'
  rw [Orbit.project_smul,mul_smul,hf',inv_smul_smul]

theorem bottom {g : G' K} {f : K →+* K} {P W : Fin 4 → Orbit.Small K}
    (he : g.val = P*W) (hp : mapTuple f P = P) :
    W 0 * (g⁻¹ * G'.map f g).val 0 = f.mapMatrix (W 0) := by
  have hu := g.isUnit_det 0
  rw [he, Pi.mul_apply,Matrix.det_mul] at hu
  have h : g.val 0 * (g⁻¹ * G'.map f g).val 0 = f.mapMatrix (g.val 0) := by
    change (g * (g⁻¹ * G'.map f g)).val 0 = _
    rw [mul_inv_cancel_left]; rfl
  have hp₀ : f.mapMatrix (P 0) = P 0 := congrFun hp 0
  rw [he,Pi.mul_apply,mul_assoc,map_mul,hp₀] at h
  exact cancel_left (isUnit_of_mul_isUnit_left hu) h

variable [CharZero K] [IsAlgClosed K]
theorem point_section {a b r s u A x y : K}
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    {h : (weier a b r s).toAffine.Nonsingular u A}
    {p : (weier a b r s).toAffine.Nonsingular x y}
    (hq : Point.some u A h + Point.some u A h = Point.some x y p)
    (ha : A ≠ 0) (hb : A+a*u+b ≠ 0)
    {P : Fin 4 → Orbit.Small K} (hp : factor P * (-y) = 1) :
    ∃ g : G K, g • B0 a b r s = transform P (CQ a r s x y) ∧
      ∀ f : K →+* K, f a = a → f b = b → f r = r → f s = s →
        f x = x → f y = y → mapTuple f P = P →
      ∀ (T : (weier a b r s).toAffine.Point) (ht : T+T=0)
        (h' : (weier a b r s).toAffine.Nonsingular (f u) (f A)),
        Point.some u A h + T = Point.some (f u) (f A) h' →
        g⁻¹ * G.map f g = inclusion T ht := by
  obtain ⟨W,hw,hB,d,hd',hw₀⟩ := raw_point hq ha hb
  let g : G' K := ⟨P*W, by rw [Orbit.factor_mul,hw,hp]⟩
  have htg : g • B0 a b r s = transform P (CQ a r s x y) := by
    change transform (P*W) _ = _
    rw [Orbit.transform_mul,hB]
  refine ⟨project g,htg,fun f fa fb fr fs fx fy fp T ht h' he => ?_⟩
  have hf : project (g⁻¹ * G'.map f g) • B0 a b r s = B0 a b r s :=
    fixes (by rw [Orbit.map_B0,fa,fb,fr,fs])
      (by rw [htg,map_transform,map_CQ,fa,fr,fs,fx,fy,fp])
  have hD := (tangent_equations hq).1
  have hE : 2*f A+a*f u+b ≠ 0 := by
    simpa only [map_add,map_mul,map_ofNat,fa,fb] using (map_ne_zero f).2 hD
  rw [G.map_project, ← map_inv, ← map_mul]
  apply cocycle_test hd hr hD hE _ hf hd' ((map_ne_zero f).2 hd') _ ht he
  have h₀ := bottom (g:=g) (f:=f) (W:=W) rfl fp
  rw [hw₀,map_smul,map_shift] at h₀
  simp only [tangent,map_add,map_div₀,map_sub,map_mul,map_pow,map_ofNat,
    fa,fb,fr,fs] at h₀
  exact h₀

end TwoMarked.Obstruction.Transport

#print axioms TwoMarked.Obstruction.Transport.point_section
