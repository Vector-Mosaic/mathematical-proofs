import MaskShapes
import DescentTheorem
import ArithmeticCells

/-! # From eligible labels to a single shape family

There is no loss of a marked-label or a stabilizer factor in this step.
Disjointness of the integral orbits follows from the equality of their
rational labels and the injection of the common dilation. -/

noncomputable section
open TwoMarked.Orbit TwoMarked.Glue TwoMarked.Comparison
open scoped Classical
namespace TwoMarked.Mask

variable {q P N : ℕ} {x : Label} {o : IntegralOrbit} {F : Finset Label} {C : ℝ}

theorem eligible {m : ℕ} {u : Coverage.Quad m} (hu : Exhaust.Witnessed u)
    (hx : x ∈ Exhaust.unitFamily u N) : Eligible x := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := Exhaust.tests hu
  exact ⟨(mem_below.mp hx).2.2,Witness.noRepeated hq (h _ _ hx).1,Exhaust.irreducible hu hx⟩

theorem finite_classes (q : ℕ) (hx : Eligible x) : (genuine q x).Finite := by
  have := Selmer.Descent.finite_source hx.1 (UpperBound.separate_of_distinct hx.2.1) q
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (dilation q x))

theorem mem_classes {c : RationalOrbit} (hx : Eligible x) :
    c ∈ (W q P x).classes ↔ c ∈ genuine q x := by
  change c ∈ points x _ ↔ _
  rw [points,dite_eq_left (And.intro hx (finite_classes q hx))]
  exact Set.Finite.mem_toFinset _

theorem trivial {B : Mat ℚ} (hx : Eligible x)
    (hb : label B = Projection.scaled 4 x) (g : G ℚ) (he : g • B = B) : g = 1 := by
  have h : label ((2 : ℚ)⁻¹ • B) = Selmer.Descent.data ℚ x := by
    rw [label_scale,hb]
    norm_num [Projection.scaled,dilate,Selmer.Descent.data]
    exact ⟨by ring,by ring,by ring,by ring⟩
  exact Selmer.Descent.trivial_labeled hx.1 hx.2.1 hx.2.2 h g (by rw [commute,he])

theorem free {c : RationalOrbit} (hx : Eligible x) (h : c ∈ genuine q x) : Free c :=
  trivial hx ((show Everywhere q x c.out from h) 0).label

theorem real_regular (ho : o ∈ (W q P x).raw) {A : Mat ℤ} (he : integralOrbit A = o) :
    RealCount.Regular A := by
  have hD : Glue.D A ≠ 0 :=
    (regular_int (congrArg forget he)).mp (regular_raw (member ho).1.1 (member ho).2)
  intro i
  rw [QuarticGap.disc_quarticOf_eq _ i 0,RealCount.realMat,← QuarticGap.map_quarticOf,
    ← QuarticGap.map_disc]
  change ((Glue.D A : ℤ) : ℝ) ≠ 0
  exact_mod_cast hD

def BoxAt (x : Label) (C : ℝ) : Prop := ∀ A : Mat ℤ,
  label (rationalize A) = Projection.scaled 4 x →
  LocalLift.Soluble (real (rationalize A)) → RealCount.HasBoundedRep A C

theorem finite_raw (q P : ℕ) (hC : 1 ≤ C) (hb : BoxAt x C) : (raw q P x).Finite := by
  apply (RealCount.finite_orbits (P := fun B => Passes q P x (rationalize B)) hC
    (fun A h => ⟨hb A h.label h.arch,h.irred⟩)).subset
  exact fun o ho => ⟨o.out,ho,integralOrbit_out o⟩

theorem mem_raw (hx : Eligible x) (hC : 1 ≤ C) (hb : BoxAt x C) :
    o ∈ (W q P x).raw ↔ o ∈ raw q P x := by
  change o ∈ points x _ ↔ _
  rw [points,dite_eq_left (And.intro hx (finite_raw q P hC hb))]
  exact Set.Finite.mem_toFinset _

theorem bounded_group (q P : ℕ) (hC : 1 ≤ C)
    (hb : ∀ x ∈ F, Eligible x → BoxAt x C) :
    Nonempty (Shapes q P F (1296*C)) := by
  have ha (a : Item) (ha : a ∈ group q P F) :
      ∃ g : G' ℤ, ∃ j : RealCount.Shape,
      (∀ s, |(↑(RealCount.coef (g • a.2.out) s) : ℝ)| ≤ RealCount.width (1296*C) j s) ∧
      RealCount.NoFirstRoot (g • a.2.out) ∧ (∀ i, (2:ℝ)^j i ≤ 1296*C) := by
    obtain ⟨hx,hr⟩ := mem_group.mp ha
    have ht := passes hr (integralOrbit_out _)
    obtain ⟨g,j,hw,hh,hj,_⟩ := RealCount.reduce_irreducible hC
      (hb _ hx (member hr).1 _ ht.label ht.arch) ht.irred
    exact ⟨g,j,hw,hh,hj⟩
  choose! g j hg using ha
  let B : Item → Mat ℤ := fun a => g a • a.2.out
  have hp (a : Item) : integralOrbit (B a) = a.2 :=
    (integralOrbit_eq.mpr ⟨project (g a),rfl⟩).trans (integralOrbit_out _)
  refine ⟨⟨j,B,⟨by linarith,fun a h => real_regular (mem_group.mp h).2 (hp a),
    ?_,fun a h => (hg a h).1⟩,fun a _ => hp a,fun a h => (hg a h).2.1,fun a h => (hg a h).2.2⟩⟩
  intro a h b k w he
  apply item_injective h k
  exact (hp a).symm.trans ((integralOrbit_eq.mpr ⟨project w,he⟩).symm.trans (hp b))

end TwoMarked.Mask
