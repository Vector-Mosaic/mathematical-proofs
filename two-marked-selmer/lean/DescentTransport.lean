import DescentHypercube
import DescentLocalHalf

/-!
# The zero class on a geometric orbit

A cocycle is zero precisely when a correcting stabilizer element
turns its chosen transporter into a rational transporter. The same
argument works at every local field with the original embedding.
-/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve
namespace TwoMarked.Selmer.Descent

def unitTensor (F : Type) [Field F] (x : Label) : Orbit.Mat F :=
  Orbit.B0 (x.1 : F) x.2.1 x.2.2.1 x.2.2.2

theorem unitTensor_map {F L : Type} [Field F] [Field L] (f : F →+* L) (x : Label) :
    f.mapMatrix (unitTensor F x) = unitTensor L x := by
  simp only [unitTensor,Orbit.map_B0,map_intCast]

namespace Stabilizer
variable {x : Label} (S : Stabilizer x)

theorem zero_attached : S.Attached 0 (unitTensor ℚ x) := by
  refine ⟨1,?_,?_⟩
  · intro σ
    have hz : cocycleValue (0 : everywhere x) σ = 0 := rfl
    rw [hz,S.datum.i_zero,map_one,mul_one]
  · rw [one_smul,liftMatrix,unitTensor_map]
    rfl

theorem zero_iff {z : everywhere x} {B : Orbit.Mat ℚ} (h : S.Attached z B) :
    (QuotientAddGroup.mk z : Sel₂ x) = 0 ↔ ∃ g : Orbit.G ℚ, g • unitTensor ℚ x = B := by
  have he := S.attached_iff h S.zero_attached
  rw [orbitOf,orbitOf,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff] at he
  exact he.symm

end Stabilizer

variable {x : Label}
section OverField
variable {L : Type} [Field L]

def translate (T : Points x L) (ht : T+T=0) : Orbit.G L :=
  Orbit.inclusion (coords x L T) (by rw [← map_add,ht,map_zero])

theorem translate_fixes (T : Points x L) (ht : T+T=0) :
    translate T ht • unitTensor L x = unitTensor L x :=
  (Orbit.inclusion_realizes _ _).fixes

variable [CharZero L] [IsAlgClosed L] (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)

include hd hr in
theorem fixed_unit_iff (g : Orbit.G L) : g • unitTensor L x = unitTensor L x ↔
    ∃ T : Points x L, ∃ ht : T+T=0, translate T ht = g := by
  rw [unitTensor,Orbit.inclusion_stabilizer (delta L hd) (separate L hr)]
  constructor
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨T,rfl⟩ := (coords x L).surjective U
    have ht : T + T = 0 := by
      apply (coords x L).injective
      rw [map_add,hu,map_zero]
    exact ⟨T,ht,rfl⟩
  · rintro ⟨T,ht,rfl⟩
    exact ⟨coords x L T,by rw [← map_add,ht,map_zero],rfl⟩

include hd hr in
theorem translate_mul_iff {T U V : Points x L} (ht : T+T=0) (hu : U+U=0) (hv : V+V=0) :
    translate T ht * translate U hu = translate V hv ↔ T+U=V := by
  have htu : coords x L T + coords x L U + (coords x L T + coords x L U) = 0 := by
    rw [← map_add,← map_add,add_add_add_comm,ht,hu,add_zero,map_zero]
  have ht' : coords x L T + coords x L T = 0 := by rw [← map_add,ht,map_zero]
  have hu' : coords x L U + coords x L U = 0 := by rw [← map_add,hu,map_zero]
  rw [translate,translate,translate,← Orbit.inclusion_add (delta L hd) (separate L hr) _ _ ht' hu' htu]
  have hi {a b : (equation x L).toAffine.Point} (ha : a+a=0) (hb : b+b=0) :
      Orbit.inclusion a ha = Orbit.inclusion b hb ↔ a = b :=
    ⟨Orbit.inclusion_injective _ _ _ _,fun e => by subst b; rfl⟩
  rw [hi,← map_add,(coords x L).injective.eq_iff]

end OverField

variable (F : Type) [Field F] [CharZero F]
    (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)

def locGroup : Orbit.G K →* Orbit.G (AlgebraicClosure F) :=
  Orbit.G.map (embedding F).toRingHom

theorem locGroup_act (τ : LocalGroup F) (u : Orbit.G K) :
    Orbit.γ F τ (locGroup F u) = locGroup F (Orbit.γ ℚ (restrict F τ) u) := by
  rw [locGroup,Orbit.γ_apply,Orbit.γ_apply,Orbit.G.map_map,Orbit.G.map_map]
  congr 2
  exact RingHom.ext fun a => (restrict_apply F τ a).symm

def coeff (F : Type) [Field F] [CharZero F] : Orbit.Mat ℚ → Orbit.Mat F :=
  (algebraMap ℚ F).mapMatrix

theorem locGroup_matrix {u : Orbit.G K} {B : Orbit.Mat ℚ} (hu : u • base x = liftMatrix B) :
    locGroup F u • unitTensor (AlgebraicClosure F) x =
      (algebraMap F (AlgebraicClosure F)).mapMatrix (coeff F B) := by
  rw [← unitTensor_map (embedding F).toRingHom,locGroup,← Orbit.G.map_smul]
  change (embedding F).toRingHom.mapMatrix (u • base x) = _
  rw [hu]
  ext i j
  change embedding F (algebraMap ℚ K (B i j)) =
    algebraMap F (AlgebraicClosure F) (algebraMap ℚ F (B i j))
  rw [AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ F (AlgebraicClosure F)]

theorem point_torsion (τ : LocalGroup F) {T : Points x (AlgebraicClosure F)} (ht : T+T=0) :
    localAct F x τ T + localAct F x τ T = 0 := by rw [← map_add,ht,map_zero]

include hd hr in
theorem translate_act (τ : LocalGroup F) {T : Points x (AlgebraicClosure F)} (ht : T+T=0) :
    Orbit.γ F τ (translate T ht) = translate _ (point_torsion F τ ht) := by
  rw [Orbit.γ_apply,translate,translate]
  exact move_inclusion hd hr _ _ _ _ (coords_localAct τ T)

def localValue (z : everywhere x) (τ : LocalGroup F) :=
  push F x (z.val (restrict F τ))

theorem value_two (z : everywhere x) (τ : LocalGroup F) :
    localValue F z τ + localValue F z τ = 0 := by
  rw [localValue,← map_add,(isCocycle z).2.1,map_zero]

theorem corrected_iff {z : everywhere x} {u : Orbit.G K}
    (hu : (stabilizer x hd hr).datum.Represents (cocycleValue z) u)
    {T : Points x (AlgebraicClosure F)} (ht : T+T=0) :
    (∀ τ, Orbit.γ F τ (locGroup F u * (translate T ht)⁻¹) =
      locGroup F u * (translate T ht)⁻¹) ↔ LocalLift F z T := by
  apply forall_congr'
  intro τ
  have hv : Orbit.γ F τ (locGroup F u) =
      locGroup F u * translate (localValue F z τ) (value_two F z τ) := by
    rw [locGroup_act]
    have h : Orbit.γ ℚ (restrict F τ) u =
        u * (stabilizer x hd hr).i (cocycleValue z (restrict F τ)) := hu _
    rw [h,map_mul]
    exact congrArg (locGroup F u * ·) (stabilizer_push F hd hr _)
  rw [map_mul,map_inv,hv,translate_act F hd hr,mul_assoc,mul_right_inj,
    mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq,translate_mul_iff hd hr,
    add_comm,eq_sub_iff_add_eq]
  rfl

theorem local_zero_iff (hv : LocallyTrivial x F) {z : everywhere x} {B : Orbit.Mat ℚ}
    (h : (stabilizer x hd hr).Attached z B) :
    localize F hd hv (QuotientAddGroup.mk z) = 0 ↔
      ∃ g : Orbit.G F, g • unitTensor F x = coeff F B := by
  obtain ⟨u,hu,he⟩ := h
  have hB := locGroup_matrix F he
  let f := algebraMap F (AlgebraicClosure F)
  rw [strict_iff_geometric]
  constructor
  · rintro ⟨T,ht,hl⟩
    have hfix := (corrected_iff F hd hr hu ht).mpr hl
    obtain ⟨g,hg⟩ := (Orbit.γ_fixed_iff F _).mp hfix
    refine ⟨g,?_⟩
    have hinj : Function.Injective (fun B : Orbit.Mat F => f.mapMatrix B) := by
      intro D C hDC
      exact Matrix.ext fun i j => f.injective (congrArg (fun m => m i j) hDC)
    apply hinj
    dsimp only [f]
    have hT : (translate T ht)⁻¹ • unitTensor (AlgebraicClosure F) x =
        unitTensor (AlgebraicClosure F) x :=
      inv_smul_eq_iff.mpr (translate_fixes T ht).symm
    rw [Orbit.G.map_smul,unitTensor_map,hg,mul_smul,hT,hB]
  · rintro ⟨g,hg⟩
    let w := Orbit.G.map f g
    have hw : w • unitTensor (AlgebraicClosure F) x = f.mapMatrix (coeff F B) := by
      unfold w
      rw [← unitTensor_map f,← Orbit.G.map_smul,hg]
    have ht : (w⁻¹ * locGroup F u) • unitTensor (AlgebraicClosure F) x =
        unitTensor (AlgebraicClosure F) x := by
      rw [mul_smul,hB,← hw,inv_smul_smul]
    obtain ⟨T,hT,hτ⟩ := (fixed_unit_iff hd hr _).mp ht
    refine ⟨T,hT,(corrected_iff F hd hr hu hT).mp ?_⟩
    rw [hτ,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul,inv_inv]
    exact (Orbit.γ_fixed_iff F w).mpr ⟨g,rfl⟩

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.Stabilizer.zero_iff
#print axioms TwoMarked.Selmer.Descent.local_zero_iff
