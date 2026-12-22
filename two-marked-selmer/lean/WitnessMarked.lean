import WitnessQuartic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange

/-! Exact marked rational points and independence in the local quotient modulo 2. -/

noncomputable section
open WeierstrassCurve
open scoped Classical WeierstrassCurve
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

lemma mark_ns (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p)
    {t : ℤ} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = third x) :
    ((model x)⁄ℚ).toAffine.Nonsingular (t : ℚ) 0 := by
  have hd : (model x).Δ ≠ 0 := fun he =>
    good_reduction hp (Or.inl hx) (by rw [he]; exact dvd_zero _)
  have hd' : ((model x)⁄ℚ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact Int.cast_ne_zero.mpr hd
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hd',Affine.equation_iff]
  rcases ht with rfl | rfl | rfl <;>
    simp [model,third,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;> ring

local instance (priority := high) : DecidableEq ℚ := fun a b => Classical.propDecidable (a=b)

lemma mark_sum {x : Label} (h : x.2.2.1 ≠ x.2.2.2)
    (h₁ : ((model x)⁄ℚ).toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
    (h₂ : ((model x)⁄ℚ).toAffine.Nonsingular (x.2.2.2 : ℚ) 0)
    (h₃ : ((model x)⁄ℚ).toAffine.Nonsingular (third x : ℚ) 0) :
    Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = -Affine.Point.some _ _ h₃ := by
  have hn : (x.2.2.1 : ℚ) ≠ (x.2.2.2 : ℚ) := by exact_mod_cast h
  rw [Affine.Point.add_of_X_ne' hn,neg_inj,Affine.Point.some.injEq,Affine.slope_of_X_ne hn]
  simp [Affine.negAddY,Affine.addX,model,third,WeierstrassCurve.baseChange,WeierstrassCurve.map]

lemma mark_local {x : Label} {t : ℤ}
    (h : ((model x)⁄ℚ).toAffine.Nonsingular (t : ℚ) 0) :
    ∃ h' : (((model x)⁄ℚ)⁄ℚ_[p]).toAffine.Nonsingular (t : ℚ_[p]) 0,
    ((model x)⁄ℚ).toAffine.pointMap ℚ_[p] (Affine.Point.some _ _ h) =
      Affine.Point.some _ _ h' := by
  rw [Affine.pointMap_some]
  have h' : (((model x)⁄ℚ)⁄ℚ_[p]).toAffine.Nonsingular
      (algebraMap ℚ ℚ_[p] (t : ℚ)) (algebraMap ℚ ℚ_[p] 0) :=
    (((model x)⁄ℚ).toAffine.map_nonsingular (algebraMap ℚ ℚ_[p]).injective (t : ℚ) 0).mpr h
  rw [map_zero,map_intCast] at h'
  exact ⟨h',by rw [Affine.Point.some.injEq]; exact ⟨map_intCast ..,map_zero ..⟩⟩

lemma noDouble_mark (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p)
    {t : ℤ} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = third x)
    (hP : ((model x)⁄ℚ).toAffine.Nonsingular (t : ℚ) 0) :
    ¬ ∃ R, R+R = ((model x)⁄ℚ).toAffine.pointMap ℚ_[p] (Affine.Point.some _ _ hP) := by
  obtain ⟨h',e⟩ := mark_local (p := p) hP
  rw [e]
  intro h
  have ha : (((model x)⁄ℚ)⁄ℚ_[p]).a₂ = 0 := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, model]
  obtain ⟨m,hm⟩ := tangent_of_double ha h' h
  apply noQuartic_padic hp hx ht m
  simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map,model] using hm

theorem marked_coords (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p) :
    let W := (model x)⁄ℚ
    ∃ (h₁ : W.toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
      (h₂ : W.toAffine.Nonsingular (x.2.2.2 : ℚ) 0),
    let P' := W.toAffine.pointMap ℚ_[p] (Affine.Point.some _ _ h₁)
    let Q' := W.toAffine.pointMap ℚ_[p] (Affine.Point.some _ _ h₂)
    ¬(∃ R, R+R=P') ∧ ¬(∃ R, R+R=Q') ∧ ¬(∃ R, R+R=P'-Q') := by
  let h₁ := mark_ns hp hx (Or.inl rfl)
  let h₂ := mark_ns hp hx (Or.inr (Or.inl rfl))
  let h₃ := mark_ns hp hx (Or.inr (Or.inr rfl))
  refine ⟨h₁,h₂,noDouble_mark hp hx (Or.inl rfl) h₁,
    noDouble_mark hp hx (Or.inr (Or.inl rfl)) h₂,?_⟩
  let f := ((model x)⁄ℚ).toAffine.pointMap ℚ_[p]
  let P := f (Affine.Point.some _ _ h₁)
  let Q := f (Affine.Point.some _ _ h₂)
  let T := f (Affine.Point.some _ _ h₃)
  have hne : x.2.2.1 ≠ x.2.2.2 := fun e => distinct_marks (Or.inl hx)
    (congrArg (fun z : ℤ => (z : ZMod p)) e)
  have hsum : P+Q = -T := by
    unfold P Q T
    rw [← map_add, mark_sum hne h₁ h₂ h₃, map_neg]
  rintro ⟨R,he⟩
  change R+R=P-Q at he
  apply noDouble_mark hp hx (Or.inr (Or.inr rfl)) h₃
  refine ⟨-(R+Q),?_⟩
  change -(R+Q) + -(R+Q) = T
  rw [← neg_add, add_add_add_comm,he]
  rw [show P-Q+(Q+Q) = P+Q by abel,hsum,neg_neg]

theorem marked (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p) :
    let W := (model x)⁄ℚ
    ∃ P Q : W.toAffine.Point,
    let P' := W.toAffine.pointMap ℚ_[p] P
    let Q' := W.toAffine.pointMap ℚ_[p] Q
    ¬(∃ R, R+R=P') ∧ ¬(∃ R, R+R=Q') ∧ ¬(∃ R, R+R=P'-Q') := by
  obtain ⟨h₁,h₂,h⟩ := marked_coords hp hx
  exact ⟨Affine.Point.some _ _ h₁,Affine.Point.some _ _ h₂,h⟩

#print axioms marked
end TwoMarked.Witness
