import ObstructionDescent
import OrbitBasic

/-!
# The matrix algebra of a projective two-dimensional twist

The equation for a fixed matrix is X c(σ) = c(σ) σ(X). The projective
scalars cancel, and local splittings conjugate these matrices to ordinary
two-by-two matrices over the local field.
-/

noncomputable section
open Filter Topology TwoMarked.Selmer
open scoped Classical
namespace TwoMarked.Obstruction

abbrev M₂ := Orbit.Small

section Matrices
variable {F L : Type} [Field F] [Field L]

theorem map_smul (f : F →+* L) (t : F) (X : M₂ F) :
    f.mapMatrix (t • X) = (f t) • f.mapMatrix X := by
  ext i j
  exact map_mul f t _

theorem map_trace (f : F →+* L) (X : M₂ F) :
    (f.mapMatrix X).trace = f X.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two,map_add]; rfl

theorem cancel_right {A X Y : M₂ F} (ha : IsUnit A.det) (h : X * A = Y * A) : X = Y := by
  simpa only [mul_assoc,Matrix.mul_nonsing_inv A ha,mul_one] using
    congrArg (fun z => z*A⁻¹) h

theorem cancel_left {A X Y : M₂ F} (ha : IsUnit A.det) (h : A * X = A * Y) : X = Y := by
  simpa only [← mul_assoc,Matrix.nonsing_inv_mul A ha,one_mul] using
    congrArg (fun z => A⁻¹*z) h

theorem trace_similar {A X Y : M₂ F} (ha : IsUnit A.det) (h : X * A = A * Y) :
    X.trace = Y.trace := by
  calc
    X.trace = (X*A*A⁻¹).trace := by rw [mul_assoc,Matrix.mul_nonsing_inv _ ha,mul_one]
    _ = Y.trace := by rw [h,Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul A ha,one_mul]

theorem det_similar {A X Y : M₂ F} (ha : IsUnit A.det) (h : X * A = A * Y) :
    X.det = Y.det := by
  apply mul_right_cancel₀ ha.ne_zero
  rw [← Matrix.det_mul,h,Matrix.det_mul,mul_comm]

end Matrices

abbrev auto (σ : G) := σ.toRingEquiv.toRingHom

theorem auto_lc (X : M₂ K) : IsLocallyConstant (fun σ : G => (auto σ).mapMatrix X) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have he : ∀ᶠ τ : G in 𝓝 σ, ∀ i j, τ (X i j) = σ (X i j) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    exact (IsLocallyConstant.iff_eventually_eq _).mp (orbit_lc _) σ
  exact he.mono fun _ h => Matrix.ext h

structure Slot where
  c : G → M₂ K
  reg : ∀ σ, IsUnit (c σ).det
  locally : IsLocallyConstant c
  factor : ∀ σ τ, ∃ d : K, d ≠ 0 ∧ c σ * (auto σ).mapMatrix (c τ) = d • c (σ*τ)

namespace Slot
variable (s : Slot)

def twist (σ : G) : M₂ K →+ M₂ K where
  toFun X := s.c σ * (auto σ).mapMatrix X * (s.c σ)⁻¹
  map_zero' := by simp
  map_add' := by intros; simp only [map_add,mul_add,add_mul]

theorem intertwine (σ : G) (X : M₂ K) :
    s.twist σ X * s.c σ = s.c σ * (auto σ).mapMatrix X := by
  change s.c σ * _ * (s.c σ)⁻¹ * s.c σ = _
  rw [mul_assoc, Matrix.nonsing_inv_mul _ (s.reg σ),mul_one]

theorem twist_mul (σ τ : G) (X : M₂ K) :
    s.twist (σ*τ) X = s.twist σ (s.twist τ X) := by
  obtain ⟨d,hd,he⟩ := s.factor σ τ
  apply cancel_right (s.reg (σ*τ))
  rw [s.intertwine]
  apply smul_right_injective _ hd
  dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul (s.twist σ _),← he]
  rw [mul_assoc,← mul_assoc (s.twist σ _),s.intertwine,mul_assoc]
  change s.c σ * ((auto σ).mapMatrix (s.c τ) * (auto σ).mapMatrix ((auto τ).mapMatrix X)) = _
  rw [← map_mul, ← s.intertwine τ,map_mul]

theorem twist_one (X : M₂ K) : s.twist 1 X = X := by
  have hc := s.twist_mul 1 1 X
  rw [one_mul] at hc
  have h := congrArg (fun Y => Y * s.c 1) hc.symm
  change s.twist 1 _ * _ = s.twist 1 X * _ at h
  rw [s.intertwine,s.intertwine] at h
  exact cancel_left (s.reg 1) h

def action : SemiAction (M₂ K) where
  act := s.twist
  one := s.twist_one
  mul := s.twist_mul
  semilinear σ t X := by
    change s.c σ * _ * (s.c σ)⁻¹ = σ t • (s.c σ * _ * (s.c σ)⁻¹)
    rw [map_smul, Matrix.mul_smul,Matrix.smul_mul]
    rfl
  locally X := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (auto_lc X) 1,
      (IsLocallyConstant.iff_eventually_eq _).1 s.locally 1] with σ hX hc
    change s.c σ * _ * (s.c σ)⁻¹ = X
    rw [hc,hX]
    exact s.twist_one X

def Fixed (X : M₂ K) : Prop :=
  ∀ σ, X * s.c σ = s.c σ * (auto σ).mapMatrix X

theorem exists_fixed (f : M₂ K →ₗ[K] K) (X : M₂ K) (hf : f X ≠ 0) :
    ∃ Y, s.Fixed Y ∧ f Y ≠ 0 := by
  obtain ⟨Y,hY,hf'⟩ := s.action.fixed f X hf
  refine ⟨Y,fun σ => ?_,hf'⟩
  have hy : s.twist σ Y = Y := hY σ
  simpa only [hy] using s.intertwine σ Y

variable {s} {X Y : M₂ K}
theorem Fixed.sub (hx : s.Fixed X) (hy : s.Fixed Y) : s.Fixed (X-Y) := by
  intro σ
  rw [sub_mul,hx σ,hy σ,map_sub,mul_sub]

theorem Fixed.add (hx : s.Fixed X) (hy : s.Fixed Y) : s.Fixed (X+Y) := by
  intro σ
  rw [add_mul,hx σ,hy σ,map_add,mul_add]

theorem Fixed.mul (hx : s.Fixed X) (hy : s.Fixed Y) : s.Fixed (X*Y) := by
  intro σ
  rw [mul_assoc,hy σ,← mul_assoc,hx σ,map_mul,mul_assoc]

theorem fixed_one : s.Fixed 1 := fun _ => by simp

theorem Fixed.smul (hx : s.Fixed X) (q : ℚ) : s.Fixed ((q : K) • X) := by
  intro σ
  rw [Matrix.smul_mul,hx σ,map_smul,map_ratCast,Matrix.mul_smul]

theorem Fixed.trace (hx : s.Fixed X) : ∃ t : ℚ, (t : K) = X.trace := by
  have e : ∀ σ : G, σ X.trace = X.trace := by
    intro σ
    have h := trace_similar (s.reg σ) (hx σ)
    rw [map_trace] at h
    exact h.symm
  simpa using fixed_value e

theorem Fixed.norm (hx : s.Fixed X) : ∃ t : ℚ, (t : K) = -X.det := by
  have e : ∀ σ : G, σ (-X.det) = -X.det := by
    intro σ
    have h := det_similar (s.reg σ) (hx σ)
    rw [← RingHom.map_det] at h
    rw [map_neg]
    exact congrArg Neg.neg h.symm
  simpa using fixed_value e

end Slot
end TwoMarked.Obstruction
