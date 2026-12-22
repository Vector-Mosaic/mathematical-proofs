import OrbitExceptional
import DescentTorsion
import GlueMap

/-! Detect a stabilizer transformation by the image of infinity in
the first pencil. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [Field K] {a b r s : K}

theorem torsion_shift {u v : K} (hu : (weier a b r s).toAffine.Nonsingular u v)
    (ht : 2*v+a*u+b = 0) :
    ∃ g : G K, shiftAt (B0 a b r s) u (derivAt a r s u v) g := by
  have hc : derivAt a r s u v ≠ 0 := by
    have hn := ((WeierstrassCurve.Affine.nonsingular_iff' _ _).mp hu).2
    dsimp [weier,WeierstrassCurve.toAffine] at hn
    intro h
    apply hn.resolve_right (not_not.mpr ht)
    unfold derivAt at h
    linear_combination -h
  have hv : v^2 = -(u-r)*(u-s)*(u-(-r-s)) := by
    have hz := (equation_iff_curve a b r s u v).mp hu.1
    unfold curve at hz
    linear_combination v*ht - hz
  have hb : b = -2*v-a*u := by linear_combination ht
  by_cases hs : u = s
  · subst u
    have h : v = 0 := by simpa using hv
    subst v b
    exact s_shift a r s hc
  by_cases hh : u = -r-s
  · subst u
    have h : v = 0 := by simpa using hv
    subst v b
    exact h_shift a r s hc
  exact standard_shift hv hb hs hh hc

/-- A property of the effective element, independent of the chosen lift. -/
def atInfinity (g : G K) (u : K) : Prop :=
  ∃ f : G' K, project f = g ∧ f.val 0 1 0 ≠ 0 ∧ f.val 0 1 1 = u * f.val 0 1 0

theorem shiftAt.infinity {B : Mat K} {u c : K} {g : G K} (h : shiftAt B u c g) :
    atInfinity g u := by
  obtain ⟨f,hf,_,t,ht,he⟩ := h
  exact ⟨f,hf,by simp [he,xMatrix,ht],by simp [he,xMatrix,mul_comm]⟩

theorem atInfinity.ne_one {g : G K} {u : K} (h : atInfinity g u) : g ≠ 1 := by
  intro hg
  obtain ⟨f,hf,hn,_⟩ := h
  obtain ⟨_,_,he⟩ := (project_ker f).mp (hf.trans hg)
  exact hn (by simp [he])

theorem atInfinity.unique {g : G K} {u w : K} (h : atInfinity g u)
    (h' : atInfinity g w) : u = w := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨d,hd,_,he'⟩ := h'
  obtain ⟨c,_,hc⟩ := (project_eq _ _).mp (hf.trans hd.symm)
  apply mul_right_cancel₀ hn
  rw [← he,hc,Matrix.smul_apply,Matrix.smul_apply,he',smul_eq_mul,smul_eq_mul,mul_left_comm]

def realizes (T : (weier a b r s).toAffine.Point) (g : G K) : Prop :=
  (T = 0 ∧ g = 1) ∨
  ∃ x y, ∃ h : (weier a b r s).toAffine.Nonsingular x y,
    T = Point.some x y h ∧ 2*y+a*x+b=0 ∧ shiftAt (B0 a b r s) x (derivAt a r s x y) g

theorem realizes_exists {T : (weier a b r s).toAffine.Point} (ht : T+T=0) :
    ∃ g : G K, realizes T g := by
  by_cases h : T = 0
  · exact ⟨1,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨x,y,hxy,he,hh⟩ := two_coordinates ht h
  obtain ⟨g,hg⟩ := torsion_shift hxy hh
  exact ⟨g,Or.inr ⟨x,y,hxy,he,hh,hg⟩⟩

theorem realizes.fixes {T : (weier a b r s).toAffine.Point} {g : G K}
    (h : realizes T g) : g • B0 a b r s = B0 a b r s := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,_,_,_,_,h,_⟩
  · exact one_smul _ _
  exact h

theorem realizes.unique [CharZero K] {T U : (weier a b r s).toAffine.Point} {g : G K}
    (h : realizes T g) (h' : realizes U g) : T = U := by
  rcases h with ⟨ht,hg⟩|⟨x,y,hxy,rfl,ht,hs⟩ <;>
    rcases h' with ⟨hu,hg'⟩|⟨z,w,hzw,rfl,hu,hs'⟩
  · exact ht.trans hu.symm
  · exact False.elim (hs'.infinity.ne_one hg)
  · exact False.elim (hs.infinity.ne_one hg')
  · have he := hs.infinity.unique hs'.infinity
    subst z
    have hy : y = w := by linear_combination (ht-hu)/2
    subst w
    rfl

end TwoMarked.Orbit
