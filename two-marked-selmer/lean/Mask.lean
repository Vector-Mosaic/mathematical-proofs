import MaskBase
import ProjectionRecovery
import QuarticTensorDisc
import SingularFlagsBasic

/-! # Dilation and the global sieve

A raw orbit is tested only through P (and at the auxiliary place).
A class is admitted exactly when the tests hold at every place. -/

noncomputable section
open TwoMarked.Orbit TwoMarked.Glue
open scoped Classical
namespace TwoMarked.Mask

structure Passes (q P : ℕ) (x : Label) (B : Mat ℚ) : Prop where
  label : Orbit.label B = Projection.scaled 4 x
  irred : Orbit.Irreducible B
  arch : LocalLift.Soluble (real B)
  finite : ∀ p : Nat.Primes, p.val ≤ P → LocalLift.Soluble (atPlace B p)
  strict : ∀ p : Nat.Primes, p.val = q → LocalLift.HasRoot (atPlace B p)

def Everywhere (q : ℕ) (x : Label) (B : Mat ℚ) : Prop := ∀ P, Passes q P x B
def raw (q P : ℕ) (x : Label) : Set IntegralOrbit :=
  {o | Passes q P x (rationalize o.out)}
def genuine (q : ℕ) (x : Label) : Set RationalOrbit :=
  {c | Everywhere q x c.out}
def exceptional (o : IntegralOrbit) (p : ℕ) : Prop :=
  let t := (Int.castRingHom (ZMod p)).mapMatrix o.out
  SingularFlags.delta t = 0 ∧ ¬ SingularFlags.Smooth t

variable {q P : ℕ} {x : Label} {B D : Mat ℚ}

theorem Passes.act (h : Passes q P x B) (g : G ℚ) : Passes q P x (g • B) where
  label := (label_smul g B).trans h.label
  irred := (irred_smul g _).mpr h.irred
  arch := by rw [real, G.map_smul,soluble_smul]; exact h.arch
  finite p hp := by rw [atPlace,G.map_smul,soluble_smul]; exact h.finite p hp
  strict p hp := by rw [atPlace,G.map_smul,root_smul]; exact h.strict p hp

theorem passes_iff (he : rationalOrbit B = rationalOrbit D) :
    Passes q P x B ↔ Passes q P x D := by
  obtain ⟨g,rfl⟩ := rationalOrbit_eq.mp he
  exact ⟨fun h => by simpa only [inv_smul_smul] using h.act g⁻¹, fun h => h.act g⟩

theorem raw_iff {o : IntegralOrbit} (he : rationalOrbit B = forget o) :
    o ∈ raw q P x ↔ Passes q P x B := passes_iff ((forget_out o).trans he.symm)

theorem genuine_iff {c : RationalOrbit} (he : rationalOrbit B = c) :
    c ∈ genuine q x ↔ Everywhere q x B := by
  exact forall_congr' fun P => passes_iff ((rationalOrbit_out c).trans he.symm)

theorem complete {o : IntegralOrbit} (h : forget o ∈ genuine q x) : o ∈ raw q P x :=
  ((genuine_iff (forget_out o)).mp h) P

theorem scale_map {F : Type} [Field F] (f : ℚ →+* F) (B : Mat ℚ) :
    f.mapMatrix ((2 : ℚ) • B) = (2 : F) • f.mapMatrix B := by
  ext i j
  change f (2 * B i j) = 2 * f (B i j)
  rw [map_mul,map_ofNat]

theorem twice (B : Mat ℚ) : Everywhere q x ((2:ℚ) • B) ↔ Core q x B := by
  have hL : Orbit.label ((2:ℚ) • B) = Projection.scaled 4 x ↔
      Orbit.label B = Selmer.Descent.data ℚ x := by
    rw [label_scale]
    simp only [Projection.scaled,Selmer.Descent.data,dilate,Prod.mk.injEq]
    norm_num
    simp only [Prod.ext_iff]
  have h₂ : (2 : ℚ) ≠ 0 := by norm_num
  have hR : LocalLift.Soluble (real ((2:ℚ) • B)) ↔ LocalLift.Soluble (real B) := by
    rw [real,scale_map,soluble_scale (by norm_num : (2:ℝ) ≠ 0)]
  have hF (p : Nat.Primes) : LocalLift.Soluble (atPlace ((2:ℚ) • B) p) ↔
      LocalLift.Soluble (atPlace B p) := by
    rw [atPlace,scale_map,soluble_scale (by norm_num : (2:Local p) ≠ 0)]
  have hS (p : Nat.Primes) : LocalLift.HasRoot (atPlace ((2:ℚ) • B) p) ↔
      LocalLift.HasRoot (atPlace B p) := by
    rw [atPlace,scale_map,root_scale (by norm_num : (2:Local p) ≠ 0)]
  exact ⟨fun h => ⟨hL.mp (h 0).label, (irred_scale h₂ _).mp (h 0).irred,
    hR.mp (h 0).arch,fun p => (hF p).mp ((h p.val).finite p le_rfl),
    fun p hp => (hS p).mp ((h 0).strict p hp)⟩, fun h _ =>
    ⟨hL.mpr h.label,(irred_scale h₂ _).mpr h.irred,hR.mpr h.arch,
    fun p _ => (hF p).mpr (h.finite p),fun p hp => (hS p).mpr (h.strict p hp)⟩⟩

def mul (c : ℚ) : RationalOrbit → RationalOrbit :=
  Quotient.lift (fun B => rationalOrbit (c • B)) fun B D he => by
    obtain ⟨g,rfl⟩ := rationalOrbit_eq.mp (Quotient.sound he)
    exact rationalOrbit_eq.mpr ⟨g,commute c g D⟩

def twiceOrbit : RationalOrbit ≃ RationalOrbit where
  toFun := mul 2
  invFun := mul (2 : ℚ)⁻¹
  left_inv := by
    intro o
    obtain ⟨B,rfl⟩ := Quotient.exists_rep o
    change rationalOrbit ((2 : ℚ)⁻¹ • ((2 : ℚ) • B)) = rationalOrbit B
    rw [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
  right_inv := by
    intro o
    obtain ⟨B,rfl⟩ := Quotient.exists_rep o
    change rationalOrbit ((2 : ℚ) • ((2 : ℚ)⁻¹ • B)) = rationalOrbit B
    rw [smul_inv_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem twice_iff (c : RationalOrbit) : c ∈ source q x ↔ twiceOrbit c ∈ genuine q x := by
  constructor
  · rintro ⟨B,rfl,h⟩
    exact (genuine_iff (B := (2:ℚ) • B) rfl).mpr ((twice B).mpr h)
  · obtain ⟨B,rfl⟩ := Quotient.exists_rep c
    intro hh
    exact ⟨B,rfl,(twice B).mp ((genuine_iff (B := (2:ℚ) • B) rfl).mp hh)⟩

def dilation (q : ℕ) (x : Label) : ↥(source q x) ≃ ↥(genuine q x) :=
  twiceOrbit.subtypeEquiv (fun c => twice_iff c)

theorem disc_of_label (h : Orbit.label B = Projection.scaled 4 x) :
    discQ B = 256 * (4:ℚ)^12 * (model x).Δ := by
  change QuarticGap.disc (QuarticGap.quarticOf B 0) = _
  rw [QuarticGap.disc_quarticOf h,Projection.scaled_delta,mul_assoc]

theorem int_disc {A : Mat ℤ} (h : Orbit.label (rationalize A) = Projection.scaled 4 x) :
    Glue.D A = 256 * (4:ℤ)^12 * (model x).Δ := by
  apply Int.cast_injective (α := ℚ)
  rw [D_cast,disc_of_label h]
  push_cast
  norm_num

theorem nonsingular (hd : (model x).Δ ≠ 0) (h : Orbit.label B = Projection.scaled 4 x) :
    discQ B ≠ 0 := by
  rw [disc_of_label h]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)

theorem regular (hd : (model x).Δ ≠ 0) {c : RationalOrbit} (h : c ∈ genuine q x) :
    Regular c := nonsingular hd ((show Everywhere q x c.out from h) 0).label

theorem regular_raw (hd : (model x).Δ ≠ 0) {o : IntegralOrbit} (h : o ∈ raw q P x) :
    Regular (forget o) :=
  (regular_of (forget_out o)).mpr
    (nonsingular hd (show Passes q P x (rationalize o.out) from h).label)

end TwoMarked.Mask

#print axioms TwoMarked.Mask.dilation
#print axioms TwoMarked.Mask.int_disc
