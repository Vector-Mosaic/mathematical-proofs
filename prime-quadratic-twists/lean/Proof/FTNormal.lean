import FTBase

/-!
# Analytic coordinates of a projective point

Every representative is a nonzero scalar multiple of the raw triple.
Division by the chosen nonzero coordinate is independent of this scalar.
For an analytic family of representatives the same coordinate stays
nonzero on a neighbourhood and gives analytic normalized coordinates.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Filter
open scoped Classical WeierstrassCurve Topology

variable {W : WeierstrassCurve ℂ} {P : W.toAffine.Point} {r : Triple} {k : Fin 3}

theorem raw_rep (P : W.toAffine.Point) : Represents P (raw P) := by
  by_cases hp : P = 0 <;> simp [Represents, raw, hp]

private theorem rep_scale (h : Represents P r) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, r i = raw P i * c := by
  by_cases hp : P = 0
  · subst P
    obtain ⟨hx, hy, hz⟩ := Represents.zero.mp h
    refine ⟨r 1, hy, fun i => ?_⟩
    fin_cases i <;> simp [raw, hx, hz]
  · obtain ⟨hx, hy, hz⟩ := (Represents.of_ne_zero hp).mp h
    refine ⟨r 2, hz, fun i => ?_⟩
    fin_cases i <;> simp [raw, hp, hx, hy]

theorem raw_ne (h : Represents P r) : raw P k ≠ 0 ↔ r k ≠ 0 := by
  obtain ⟨c, hc, h⟩ := rep_scale h
  simp [h k, hc]

theorem normal_eq (h : Represents P r) (k : Fin 3) : normal k r = normPoint k P := by
  obtain ⟨c, hc, h⟩ := rep_scale h
  funext i
  rw [normPoint, normal, normal, h i, h k, mul_div_mul_right _ _ hc]

theorem norm_rep (P : W.toAffine.Point) {k : Fin 3} (h : raw P k ≠ 0) :
    Represents P (normPoint k P) := by
  have he : normPoint k P = (raw P k)⁻¹ • raw P := by
    funext i
    simp [normPoint, normal, div_eq_mul_inv, mul_comm]
  rw [Represents.iff_class, Represents.iff_class.mp (raw_rep P), he,
    WeierstrassCurve.Projective.smul_eq _ (isUnit_iff_ne_zero.mpr (inv_ne_zero h))]

theorem analytic_normal (h : r k ≠ 0) : AnalyticAt ℂ (normal k) r := by
  have hu (i : Fin 3) : AnalyticAt ℂ (fun z : Triple => z i) r :=
    (ContinuousLinearMap.proj i : Triple →L[ℂ] ℂ).analyticAt r
  exact AnalyticAt.pi (𝕜 := ℂ) (e := r) (Fm := fun _ : Fin 3 => ℂ)
    (f := fun i (z : Triple) => z i / z k) fun i => (hu i).div (hu k) h

theorem HolAt.normalized {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : A → W.toAffine.Point} {x : A} (hf : HolAt f x) {k : Fin 3}
    (h : raw (f x) k ≠ 0) :
    AnalyticAt ℂ (normPoint k ∘ f) x ∧ ∀ᶠ y in 𝓝 x, raw (f y) k ≠ 0 := by
  obtain ⟨r, hr, hrep⟩ := hf
  have hx : r x k ≠ 0 := (raw_ne hrep.self_of_nhds).mp h
  refine ⟨((analytic_normal hx).comp hr).congr ?_, ?_⟩
  · filter_upwards [hrep] with y hy using normal_eq hy k
  · have hc : ContinuousAt (fun y => r y k) x :=
      (continuous_apply k).continuousAt.comp hr.continuousAt
    filter_upwards [hrep, hc.eventually_ne hx] with y hy hky using (raw_ne hy).mpr hky

#print axioms raw_rep
#print axioms norm_rep
#print axioms normal_eq
#print axioms raw_ne
#print axioms analytic_normal
#print axioms HolAt.normalized

end PrimeTwists.ModularMap
