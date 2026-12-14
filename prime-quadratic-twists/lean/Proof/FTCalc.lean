import FTDiff
import FTLocal

/-!
# Linearity of the elliptic differential and the Hecke relation

Holomorphic maps on the upper half-plane form an additive subgroup.
Each component of the differential at a fixed argument defines an
additive homomorphism on that subgroup.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Filter UpperHalfPlane
open scoped Classical WeierstrassCurve Topology UpperHalfPlane

variable {W : WeierstrassCurve ℂ} {f g : ℍ → W.toAffine.Point}

theorem Hol.const (R : W.toAffine.Point) : Hol (fun _ => R) :=
  fun τ => HolAt.const R (τ : ℂ)

theorem Hol.add (hf : Hol f) (hg : Hol g) : Hol (fun τ => f τ + g τ) :=
  fun τ => (hf τ).add (hg τ)

theorem Hol.neg (hf : Hol f) : Hol (fun τ => -f τ) :=
  fun τ => (hf τ).neg

theorem Hol.sub (hf : Hol f) (hg : Hol g) : Hol (fun τ => f τ - g τ) :=
  fun τ => (hf τ).sub (hg τ)

private def holMaps (W : WeierstrassCurve ℂ) : AddSubgroup (ℍ → W.toAffine.Point) where
  carrier := {f | Hol f}
  zero_mem' := Hol.const 0
  add_mem' := Hol.add
  neg_mem' := Hol.neg

theorem Hol.zsmul (hf : Hol f) (a : ℤ) : Hol (fun τ => a • f τ) :=
  (holMaps W).zsmul_mem hf a

theorem Hol.sum {J : Type} [Fintype J] {u : J → ℍ → W.toAffine.Point}
    (hu : ∀ j, Hol (u j)) : Hol (fun τ => ∑ j, u j τ) := by
  have h : Hol (∑ j, u j) := (holMaps W).sum_mem (fun j _ => hu j)
  simpa only [← Finset.sum_apply] using h

theorem diff_const (i : Fin 3) (R : W.toAffine.Point) (τ : ℍ) :
    diff i (fun _ => R) τ = 0 := by
  simp [diff, dlog]

theorem diff_add (i : Fin 3) (hf : Hol f) (hg : Hol g) (τ : ℍ) :
    diff i (fun σ => f σ + g σ) τ = diff i f τ + diff i g τ :=
  dlog_add i (hf τ) (hg τ)

private def diffHom (i : Fin 3) (τ : ℍ) : holMaps W →+ ℂ where
  toFun f := diff i f.val τ
  map_zero' := diff_const i 0 τ
  map_add' f g := diff_add i f.property g.property τ

private theorem diffHom_apply (i : Fin 3) (τ : ℍ) (f : holMaps W) :
    diffHom i τ f = diff i f.val τ := rfl

theorem diff_neg (i : Fin 3) (hf : Hol f) (τ : ℍ) :
    diff i (fun σ => -f σ) τ = -diff i f τ := by
  have h := map_neg (diffHom (W := W) i τ) ⟨f,hf⟩
  rw [diffHom_apply, diffHom_apply, AddSubgroup.coe_neg] at h
  exact h

theorem diff_sub (i : Fin 3) (hf : Hol f) (hg : Hol g) (τ : ℍ) :
    diff i (fun σ => f σ - g σ) τ = diff i f τ - diff i g τ := by
  have h := map_sub (diffHom (W := W) i τ) ⟨f,hf⟩ ⟨g,hg⟩
  rw [diffHom_apply, diffHom_apply, diffHom_apply, AddSubgroup.coe_sub] at h
  exact h

theorem diff_zsmul (i : Fin 3) (hf : Hol f) (a : ℤ) (τ : ℍ) :
    diff i (fun σ => a • f σ) τ = (a : ℂ) * diff i f τ := by
  have h := map_zsmul (diffHom (W := W) i τ) a ⟨f,hf⟩
  rw [diffHom_apply, diffHom_apply, zsmul_eq_mul, AddSubgroup.coe_zsmul] at h
  exact h

theorem diff_sum {J : Type} [Fintype J] {u : J → ℍ → W.toAffine.Point}
    (i : Fin 3) (hu : ∀ j, Hol (u j)) (τ : ℍ) :
    diff i (fun σ => ∑ j, u j σ) τ = ∑ j, diff i (u j) τ := by
  let v : J → holMaps W := fun j => ⟨u j, hu j⟩
  have h := map_sum (diffHom (W := W) i τ) v Finset.univ
  have hv : (∑ j, v j).val = (fun σ => ∑ j, u j σ) := by
    rw [← AddSubgroup.subtype_apply, map_sum]
    exact funext fun σ => Finset.sum_apply _ _ _
  rw [← hv]
  exact h

section Composition
variable (u : ℍ → ℍ) (U : ℂ → ℂ) (he : ∀ τ : ℍ, U τ = ↑(u τ))
  (ha : ∀ τ : ℍ, AnalyticAt ℂ U (τ : ℂ))

include he in
private theorem local_precomp (f : ℍ → W.toAffine.Point) (τ : ℍ) :
    ((f ∘ u) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (f ∘ ofComplex) ∘ U := by
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds τ.im_pos]
    with z hz
  have h : 0 < z.im := hz
  have hu : U z = ↑(u ⟨z,h⟩) := he ⟨z,h⟩
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos h, hu, ofComplex_apply]

include he ha in
theorem Hol.precomp (hf : Hol f) : Hol (f ∘ u) := by
  intro τ
  have h : HolAt (f ∘ ofComplex) (U τ) := by rw [he]; exact hf (u τ)
  obtain ⟨r,hr,heq⟩ := h.comp (ha τ)
  refine ⟨r,hr,?_⟩
  filter_upwards [local_precomp u U he f τ, heq] with z hz hrep
  rw [hz]
  exact hrep

include he ha in
theorem diff_precomp (i : Fin 3) (hf : Hol f) (τ : ℍ) :
    diff i (f ∘ u) τ = diff i f (u τ) * deriv U (τ : ℂ) := by
  have h : HolAt (f ∘ ofComplex) (U τ) := by rw [he]; exact hf (u τ)
  rw [diff, dlog_congr i (local_precomp u U he f τ), dlog_comp i h (ha τ), he]
  rfl

end Composition

section Hecke
variable (p : ℕ) [Fact p.Prime]

theorem Hol.up (hf : Hol f) : Hol (f ∘ Hecke.up p) :=
  hf.precomp _ (fun z => (p : ℂ) * z) (fun _ => rfl)
    (fun _ => analyticAt_const.mul analyticAt_id)

theorem Hol.down (hf : Hol f) (j : Fin p) : Hol (f ∘ Hecke.down p j) :=
  hf.precomp _ (fun z => (z + (j.val : ℂ)) / (p : ℂ)) (fun _ => rfl)
    (fun _ => (analyticAt_id.add analyticAt_const).div_const)

theorem diff_up (i : Fin 3) (hf : Hol f) (τ : ℍ) :
    diff i (f ∘ up p) τ = (p : ℂ) * diff i f (up p τ) := by
  have hd := ((hasDerivAt_id' (τ : ℂ)).const_mul (p : ℂ)).deriv
  rw [diff_precomp _ (fun z => (p : ℂ) * z) (fun _ => rfl)
    (fun _ => analyticAt_const.mul analyticAt_id) i hf, hd, mul_one, mul_comm]

theorem diff_down (i : Fin 3) (hf : Hol f) (j : Fin p) (τ : ℍ) :
    diff i (f ∘ down p j) τ = diff i f (down p j τ) / p := by
  have hd := (((hasDerivAt_id' (τ : ℂ)).add_const (j.val : ℂ)).div_const (p : ℂ)).deriv
  rw [diff_precomp _ (fun z => (z + (j.val : ℂ)) / (p : ℂ)) (fun _ => rfl)
    (fun _ => (analyticAt_id.add analyticAt_const).div_const) i hf, hd,
    mul_one_div]

end Hecke

/-- Translation by a fixed point disappears on differentiation. The two
types of quotient lattices contribute the slopes p and 1/p. -/
theorem diff_hecke {B : ShortCurve} {n : ℕ} (P : Parameter B n) (hP : Hol (atTau P))
    (p : ℕ) [Fact p.Prime] (a : ℤ) {R : (B.model⁄ℂ).toAffine.Point}
    (h : ∀ τ, along P p a τ = R) (i : Fin 3) (τ : ℍ) :
    (p : ℂ) * diff i (atTau P) (up p τ) +
      (∑ j : Fin p, diff i (atTau P) (down p j τ)) / p =
      (a : ℂ) * diff i (atTau P) τ := by
  have hu := hP.up p
  have hv (j : Fin p) := hP.down p j
  have hs := Hol.sum hv
  have he := diff_sub i (hu.add hs) (hP.zsmul a) τ
  change diff i (along P p a) τ = _ at he
  rw [show along P p a = fun _ => R from funext h, diff_const, diff_add i hu hs,
    diff_zsmul i hP, diff_up p i hP, diff_sum i hv] at he
  simp only [diff_down p i hP, ← Finset.sum_div] at he
  exact sub_eq_zero.mp he.symm

#print axioms Hol.const
#print axioms Hol.add
#print axioms Hol.neg
#print axioms Hol.sub
#print axioms Hol.zsmul
#print axioms Hol.sum
#print axioms diff_const
#print axioms diff_add
#print axioms diff_neg
#print axioms diff_sub
#print axioms diff_zsmul
#print axioms diff_sum
#print axioms Hol.precomp
#print axioms diff_precomp
#print axioms Hol.up
#print axioms Hol.down
#print axioms diff_up
#print axioms diff_down
#print axioms diff_hecke
end PrimeTwists.ModularMap
