import OrbitRoots
import OrbitKernel
import GlueSound
import LocalLiftRoot

/-! The label and the three quartic conditions on a mask are invariant under
the effective group. Central dilation has the stated weight on the label
and multiplies every quartic by a fourth power. -/

noncomputable section
namespace TwoMarked.Mask
open Orbit QuarticGap
variable {K : Type} [Field K]

theorem label_smul (g : G K) (B : Mat K) : label (g • B) = label B := by
  obtain ⟨f,rfl⟩ := project_surjective g
  exact label_invariant f.property B

theorem commute (c : K) (g : G K) (B : Mat K) : g • (c • B) = c • (g • B) := by
  obtain ⟨f,rfl⟩ := project_surjective g
  simp only [project_smul,G'.smul_def,transform,Matrix.mul_smul,Matrix.smul_mul]

private def accepts (P : K → Prop) (B : Mat K) : Prop :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ P (eval (firstQuartic B) x y)

private lemma pull (P : K → Prop) (hP : ∀ a x, P x → P (a^2*x))
    (g : G K) (B : Mat K) : accepts P (g • B) → accepts P B := by
  obtain ⟨f,rfl⟩ := project_surjective g
  rintro ⟨x,y,hxy,h⟩
  let m := f.val 0
  refine ⟨m 0 0*x+m 1 0*y,m 0 1*x+m 1 1*y,?_,?_⟩
  · by_contra! hn
    have hd : m.det ≠ 0 := (f.isUnit_det 0).ne_zero
    rcases hxy with hx | hy
    · apply mul_ne_zero hd hx
      rw [Matrix.det_fin_two]
      linear_combination m 1 1*hn.1 - m 1 0*hn.2
    · apply mul_ne_zero hd hy
      rw [Matrix.det_fin_two]
      linear_combination m 0 0*hn.2 - m 0 1*hn.1
  · unfold m
    rw [transforms_firstQuartic f.val B f.property x y]
    exact hP _ _ h

private lemma descent (P : K → Prop) (hP : ∀ a x, P x → P (a^2*x))
    (g : G K) (B : Mat K) : accepts P (g • B) ↔ accepts P B :=
  ⟨pull P hP g B,fun h => pull P hP g⁻¹ (g • B) (by rwa [inv_smul_smul])⟩

private lemma square_mul (a x : K) (h : IsSquare x) : IsSquare (a^2*x) :=
  (show IsSquare (a^2) from ⟨a,sq a⟩).mul h

theorem soluble_smul (g : G K) (B : Mat K) :
    LocalLift.Soluble (g • B) ↔ LocalLift.Soluble B :=
  descent IsSquare square_mul g B

theorem root_smul (g : G K) (B : Mat K) :
    LocalLift.HasRoot (g • B) ↔ LocalLift.HasRoot B :=
  descent (· = 0) (fun a x h => by rw [h,mul_zero]) g B

theorem irred_smul (g : G K) (B : Mat K) :
    Orbit.Irreducible (g • B) ↔ Orbit.Irreducible B :=
  ⟨fun h i hi => h i (hi.smul g), fun h i hi => h i hi.pull⟩

private def frames (c : K) : Fin 4 → Orbit.Small K :=
  fun i => ![1,1,1,c] i • (1 : Orbit.Small K)

private lemma frames_action (c : K) (B : Mat K) : transform (frames c) B = c • B := by
  unfold frames
  simpa [Fin.prod_univ_four] using transform_smul ![1,1,1,c] 1 B

theorem label_scale (c : K) (B : Mat K) :
    label (c • B) = dilate (c^2) (label B) := by
  rw [← frames_action, label_transform]
  simp [factor,frames]

theorem eval_scale (c : K) (B : Mat K) (x y : K) :
    eval (firstQuartic (c • B)) x y = c^4 * eval (firstQuartic B) x y := by
  rw [← frames_action, firstQuartic_covariant]
  simp [frames,sub₀,sub₁,←pow_mul]

theorem eval_scale_at (c : K) (B : Mat K) (i : Fin 4) (x y : K) :
    eval (quarticOf (c • B) i) x y = c^4 * eval (quarticOf B i) x y := by
  have he : orient (c • B) i = c • orient B i := by
    fin_cases i <;> rfl
  rw [quarticOf,quarticOf,he,eval_scale]

private lemma accepts_scale (P : K → Prop) (hP : ∀ a x, P x → P (a^2*x))
    (c : K) (B : Mat K) : accepts P B → accepts P (c • B) := by
  rintro ⟨x,y,hxy,h⟩
  refine ⟨x,y,hxy,?_⟩
  rw [eval_scale,show c^4 = (c^2)^2 by ring]
  exact hP _ _ h

theorem soluble_scale {c : K} (hc : c ≠ 0) (B : Mat K) :
    LocalLift.Soluble (c • B) ↔ LocalLift.Soluble B := by
  refine ⟨fun h => ?_,accepts_scale IsSquare square_mul c B⟩
  have h' := accepts_scale IsSquare square_mul c⁻¹ (c • B) h
  rwa [inv_smul_smul₀ hc] at h'

theorem root_scale {c : K} (hc : c ≠ 0) (B : Mat K) :
    LocalLift.HasRoot (c • B) ↔ LocalLift.HasRoot B := by
  simp only [LocalLift.HasRoot,eval_scale,mul_eq_zero,pow_ne_zero 4 hc,false_or]

theorem irred_scale {c : K} (hc : c ≠ 0) (B : Mat K) :
    Orbit.Irreducible (c • B) ↔ Orbit.Irreducible B := by
  simp only [Orbit.Irreducible,HasRoot,eval_scale_at,mul_eq_zero,pow_ne_zero 4 hc,false_or]

#print axioms label_smul
#print axioms soluble_smul
#print axioms root_smul
#print axioms irred_smul
#print axioms label_scale
#print axioms soluble_scale
#print axioms root_scale
#print axioms irred_scale
#print axioms commute
end TwoMarked.Mask
