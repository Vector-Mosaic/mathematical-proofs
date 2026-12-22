import CovolumeCenter
import CovolumeFour

/-!
# Covering the real group by its determinant components

A packet contains the three independent determinant signs and four matrices
of determinant one. Integral lifts act on the packets. In measure coordinates
their action permutes the signs and left-translates the four real matrices
by an integral determinant-one tuple depending only on the old signs.
-/
noncomputable section
open Matrix UpperHalfPlane MeasureTheory Set Real TwoMarked.Orbit
open scoped MatrixGroups Modular ENNReal Pointwise
namespace TwoMarked.Covolume

abbrev Signs := Units3 ℤ
abbrev Packet := Signs × Four ℝ

def realCast : G' ℤ →* G' ℝ := G'.map (algebraMap ℤ ℝ)

/-- The actual real lift whose four determinants are signs. -/
def packetPoint (x : Packet) : G' ℝ := realCast (step x.1) * liftFour x.2

theorem dets_cast (g : G' ℤ) (i : Fin 3) :
    (dets (realCast g) i : ℝ) = ((dets g i : ℤ) : ℝ) := by
  rw [dets_apply, dets_apply, realCast, G'.val_map, ← RingHom.map_det]
  rfl

theorem dets_packet (x : Packet) (i : Fin 3) :
    (dets (packetPoint x) i : ℝ) = ((x.1 i : ℤ) : ℝ) := by
  rw [packetPoint, map_mul, dets_liftFour, mul_one, dets_cast, dets_step]

theorem packetPoint_injective : Function.Injective packetPoint := by
  intro x y he
  have hs : x.1 = y.1 := by
    funext i
    apply Units.ext
    apply (Int.cast_injective (α := ℝ))
    rw [← dets_packet, ← dets_packet, he]
  exact Prod.ext hs (liftFour_injective (mul_left_cancel
    (show realCast (step y.1) * liftFour x.2 = realCast (step y.1) * liftFour y.2 by
      rw [← packetPoint, ← he, packetPoint, hs])))

def integralStep (γ : G' ℤ) (u : Signs) : Four ℤ :=
  stripDet ((step (dets γ * u))⁻¹ * γ * step u) (by
    rw [map_mul, map_mul, map_inv, dets_step, dets_step, mul_assoc, inv_mul_cancel])

theorem step_identity (γ : G' ℤ) (u : Signs) :
    step (dets γ * u) * liftFour (integralStep γ u) = γ * step u := by
  rw [integralStep, lift_stripDet, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem lift_translate (γ : Four ℤ) (x : Four ℝ) :
    liftFour (γ • x) = realCast (liftFour γ) * liftFour x := rfl

def move (γ : G' ℤ) (x : Packet) : Packet :=
  (dets γ * x.1, integralStep γ x.1 • x.2)

theorem move_packet (γ : G' ℤ) (x : Packet) :
    packetPoint (move γ x) = realCast γ * packetPoint x := by
  simp only [packetPoint, move, lift_translate]
  rw [← mul_assoc, ← map_mul, step_identity, map_mul, mul_assoc]

scoped instance : MulAction (G' ℤ) Packet where
  smul := move
  one_smul x := packetPoint_injective (by change packetPoint (move 1 x) = _; simp [move_packet])
  mul_smul a b x := packetPoint_injective (by
    change packetPoint (move (a*b) x) = packetPoint (move a (move b x))
    simp [move_packet, mul_assoc])

@[simp] theorem packet_smul (γ : G' ℤ) (x : Packet) :
    packetPoint (γ • x) = realCast γ * packetPoint x := move_packet γ x

scoped instance integral_countable : Countable (G' ℤ) :=
  (split (R := ℤ)).symm.injective.countable

scoped instance : MeasurableSingletonClass ℤˣ where
  measurableSet_singleton u := by
    change ∃ s : Set ℤ, MeasurableSet s ∧ Units.val ⁻¹' s = {u}
    refine ⟨{(u:ℤ)}, measurableSet_singleton _, ?_⟩
    ext v
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val (show v=u from h)⟩

scoped instance : MeasurableMul Signs := ⟨fun _ => Measurable.of_discrete, fun _ => Measurable.of_discrete⟩

def packetHaar : Measure Packet := Measure.count.prod fourHaar

def packetDomain : Set Packet := {(1 : Signs)} ×ˢ fourDomain

theorem packet_preserves (γ : G' ℤ) :
    MeasurePreserving (fun x : Packet => γ • x) packetHaar packetHaar := by
  have hf : Measurable (Function.uncurry fun (u : Signs) (x : Four ℝ) => integralStep γ u • x) :=
    measurable_from_prod_countable_right fun u => (four_preserves (integralStep γ u)).measurable
  exact (measurePreserving_mul_left (Measure.count : Measure Signs) (dets γ)).skew_product
    hf (Filter.Eventually.of_forall fun u => (four_preserves (integralStep γ u)).map_eq)

scoped instance : MeasurableConstSMul (G' ℤ) Packet :=
  ⟨fun γ => (packet_preserves γ).measurable⟩

instance : SMulInvariantMeasure (G' ℤ) Packet packetHaar :=
  ⟨fun γ _ hs => (packet_preserves γ).measure_preimage hs.nullMeasurableSet⟩

theorem packet_mass : packetHaar packetDomain = ENNReal.ofReal groupReal := by
  rw [packetHaar, packetDomain, Measure.prod_prod, Measure.count_singleton, one_mul, four_mass]

theorem integralStep_one (γ : G' ℤ) (h : dets γ = 1) :
    liftFour (integralStep γ 1) = γ := by
  simpa only [h, mul_one, map_one, one_mul] using step_identity γ 1

theorem packet_step (γ : Four ℤ) (x : Four ℝ) :
    liftFour γ • ((1 : Signs),x) = ((1 : Signs),γ • x) := by
  apply packetPoint_injective
  rw [packet_smul]
  simp [packetPoint, lift_translate]

theorem packet_cover (x : Packet) : ∃ γ : G' ℤ, γ • x ∈ packetDomain := by
  choose c hc using fun i => translate_cover (x.2 i)
  have h : c • x.2 ∈ fourDomain := fun i _ => hc i
  have e : (step x.1)⁻¹ • x = ((1 : Signs),x.2) := by
    apply packetPoint_injective
    rw [packet_smul]
    simp [packetPoint]
  refine ⟨liftFour c * (step x.1)⁻¹,?_⟩
  rw [mul_smul, e, packet_step]
  exact ⟨rfl, h⟩

theorem packet_fundamental : IsFundamentalDomain (G' ℤ) packetDomain packetHaar := by
  refine IsFundamentalDomain.mk''
    ((measurableSet_singleton _).prod measurable_fourDomain).nullMeasurableSet
    (Filter.Eventually.of_forall packet_cover) ?_
    (fun γ => (packet_preserves γ).quasiMeasurePreserving)
  intro γ hγ
  by_cases hd : dets γ = 1
  · have he : integralStep γ 1 ≠ 1 := fun h =>
      hγ (by rw [← integralStep_one γ hd, h, map_one])
    have hb : AEDisjoint fourHaar (integralStep γ 1 • fourDomain)
        ((1 : Four ℤ) • fourDomain) := four_fundamental.aedisjoint he
    rw [one_smul] at hb
    refine measure_mono_null ?_ ((Measure.quasiMeasurePreserving_snd
      (μ := (Measure.count : Measure Signs))).preimage_null hb)
    intro x hx
    refine ⟨?_, hx.2.2⟩
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx.1
    change (integralStep γ y.1) • y.2 ∈ _
    rw [show y.1 = 1 from hy.1]
    exact mem_smul_set.mpr ⟨y.2,hy.2,rfl⟩
  · apply Disjoint.aedisjoint
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    have hs : dets γ * y.1 = 1 := hx'.1
    rw [show y.1 = 1 from hy.1, mul_one] at hs
    exact hd hs

theorem packet_covolume :
    covolume (G' ℤ) Packet packetHaar = ENNReal.ofReal groupReal := by
  rw [packet_fundamental.covolume_eq_volume packetHaar, packet_mass]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.packet_covolume
