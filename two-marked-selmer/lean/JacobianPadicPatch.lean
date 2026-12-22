import JacobianPatch
import GlueMass
import GlueTranslate

/-! # A finite-place atlas for a clopen label cylinder and a root test

In a patch the set of integralizing cosets and the truth value of the
root condition are both constant. Empty domains contribute no mass and
receive a positive denominator by the singleton identity convention.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

structure Sieve (p : ℕ) [Fact p.Prime] where
  D : SectionAtlas.Family ℚ_[p]
  h : D.Padic
  L : Set (Y ℤ_[p])
  clopen : IsClopen L
  test : Prop → Prop

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)

def number : ℕ ≃ d.D.Piece := by
  have : Infinite d.D.Piece := Infinite.of_injective
    (fun j => (⟨j,⟨0,d.h.npos j⟩⟩ : d.D.Piece)) (fun _ _ h => congrArg Sigma.fst h)
  exact Classical.choice nonempty_equiv_of_countable

def accepts (u : d.D.Piece) (a : Y ℚ_[p]) :=
  d.test (LocalLift.HasRoot ((d.D.patch u.1).rep u.2 a))

def region (u : d.D.Piece) : Set (Y ℚ_[p]) :=
  {a | a ∈ d.D.region u.1 ∧ a ∈ includeLabel p '' d.L ∧ d.accepts u a}

def mask : Set (Slots → ℤ_[p]) :=
  (readLabel ∘ padicMatrix) ⁻¹' (includeLabel p '' d.L)

def η := (PadicBox.μ p (Fin 4)).restrict d.L
def weight := finiteWeight d.mask d.test

theorem clopen_mask : IsClopen d.mask :=
  (include_clopen _ d.clopen).preimage (readLabel_continuous.comp continuous_padicMatrix)

theorem constant {u : d.D.Piece} {a b : Y ℚ_[p]} (ha : a ∈ d.D.region u.1)
    (hb : b ∈ d.D.region u.1) : d.accepts u a ↔ d.accepts u b := by
  rw [accepts,accepts,propext (d.h.root u.1 u.2 a ha b hb)]

theorem region_clopen (u : d.D.Piece) : IsClopen (d.region u) := by
  rcases (d.region u).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he]; exact isClopen_empty
  have he : d.region u = d.D.region u.1 ∩ (includeLabel p '' d.L) := by
    ext b
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,(d.constant ha.1 h.1).mp ha.2.2⟩⟩
  rw [he]
  exact (d.h.clopen _).inter (include_clopen _ d.clopen)

theorem chosen (u : d.D.Piece) :
    ∃ Q : Set (LocalCoset p), Q.Finite ∧ Q.Nonempty ∧
      ∀ a ∈ d.region u, choices ((d.D.patch u.1).rep u.2 a) = Q := by
  rcases (d.region u).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact ⟨{localClass 1},finite_singleton _,singleton_nonempty _,
      fun _ h => by rw [he] at h; contradiction⟩
  · have hi := d.h.integral u.1 u.2 _ ha.1
    exact ⟨_,Packet.finite_choices (d.h.sound _ _ ha.1) hi,⟨_,choices_one.mpr hi⟩,
      fun _ hb => d.h.choices _ _ _ hb.1 _ ha.1⟩

def Q (u : d.D.Piece) := (d.chosen u).choose

theorem eq_choices {u : d.D.Piece} {a : Y ℚ_[p]} (ha : a ∈ d.region u) :
    choices ((d.D.patch u.1).rep u.2 a) = d.Q u := (d.chosen u).choose_spec.2.2 _ ha

def cell (u : d.D.Piece) : Set (Slots → ℤ_[p]) :=
  (fun x => PadicVolume.inclusion p Col (x ∘ pos)) ⁻¹'
    Packet.saturation (d.D.patch u.1) u.2 (d.region u)

def atlas : Atlas (Y ℤ_[p]) (Slots → ℤ_[p]) where
  labels i := includeLabel p ⁻¹' d.region (d.number i)
  tensors i := d.cell (d.number i)
  e i := (d.D.patch (d.number i).1).e
  m i := (d.Q (d.number i)).ncard

theorem label_meas (i : ℕ) : MeasurableSet (d.atlas.labels i) := by
  have hc : Continuous (includeLabel p) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  exact ((d.region_clopen _).preimage hc).isClosed.measurableSet

theorem label_sub (i : ℕ) : d.atlas.labels i ⊆ d.L := by
  intro a ha
  obtain ⟨b,hb,he⟩ := ha.2.1
  exact include_injective p he ▸ hb

theorem epos (i : ℕ) : 0 < d.atlas.e i := d.h.epos _

theorem mpos (i : ℕ) : 0 < d.atlas.m i :=
  (Set.ncard_pos (d.chosen _).choose_spec.1).mpr (d.chosen _).choose_spec.2.1

end Sieve
end TwoMarked.Jacobian.FinitePlace
