import MaskReduction
import UpperIntegral
import NodalMaskSoluble

/-! # A finite mask with the correct arithmetic interpretation

Every everywhere-soluble class has an integral representative.
The supports and multiplicities refer to the very same orbits as
the finite tests. No tail or integral estimate enters this file.
-/
noncomputable section
open TwoMarked.Orbit TwoMarked.Glue TwoMarked.Comparison
open scoped Classical
namespace TwoMarked.Mask
variable {q P : ℕ} {x : Label} {c : RationalOrbit} {o : IntegralOrbit} {C : ℝ}

theorem represented (hx : Eligible x) (hc : c ∈ genuine q x) : LocallyIntegral c := by
  have h : Everywhere q x c.out := hc
  have he := UpperBound.locally_integral hx.1 hx.2.1 (h 0).label
    (fun p => (h p.val).finite p le_rfl)
  rwa [rationalOrbit_out] at he

theorem size (hx : Eligible x) : (W q P x).classes.card = Nat.card (source q x) := by
  have e : ↥(W q P x).classes ≃ ↥(genuine q x) :=
    Equiv.subtypeEquivRight fun _ => mem_classes hx
  rw [← Nat.card_congr (e.trans (dilation _ _).symm),Nat.card_eq_fintype_card,
    Fintype.card_coe]

theorem strict_size [Fact q.Prime] (hq : 101 ≤ q)
    (ht : Frequency.residue q x ∈ Witness.splitGood q) (hx : Eligible x) :
    Selmer.order x = 4 * ((W q P x).classes.card + 1) := by
  rw [size hx,← Nat.card_congr (Selmer.Descent.strictOrbits hq ht),
    Selmer.Descent.order_count hq ht]
  ring

theorem all_local (hP : 17 ≤ P) (ho : o ∈ raw q P x)
    (he : ∀ p, Nat.Prime p → P < p → ¬ exceptional o p) : forget o ∈ genuine q x := by
  have ht : Passes q P x (rationalize o.out) := ho
  apply (genuine_iff (forget_out _)).mpr
  intro n
  refine ⟨ht.label,ht.irred,ht.arch,fun p _ => ?_,ht.strict⟩
  rcases le_or_gt p.val P with h|h
  · exact ht.finite p h
  exact NodalLift.soluble (hP.trans h.le) (he p.val p.property h)

theorem whole (hx : Eligible x) (hC : 1 ≤ C) (hb : BoxAt x C) :
    Complete (W q P x).raw (W q P x).classes := by
  intro o h
  exact (mem_raw hx hC hb).mpr (complete ((mem_classes hx).mp h))

theorem sound (hP : 17 ≤ P) (hx : Eligible x) (hC : 1 ≤ C) (hb : BoxAt x C) :
    (W q P x).Sound P x := by
  apply window_sound _ _ _ _ _ (whole hx hC hb)
  · exact fun c h => represented hx ((mem_classes hx).mp h)
  · exact fun c h => regular hx.1 ((mem_classes hx).mp h)
  · exact fun c h => free hx ((mem_classes hx).mp h)
  · exact fun o h he => (mem_classes hx).mpr (all_local hP (member h).2 he)
  · exact fun o h _ hp _ he => NodalLift.orbitMult_supported (member h).2 hp he

theorem ordinary (hP : 17 ≤ P) (hx : Eligible x) (hC : 1 ≤ C) (hb : BoxAt x C) :
    UpperBound.Ordinary x (W 0 P x) := by
  have hs := sound (q := 0) hP hx hC hb
  refine ⟨?_,hs.represented,hs.glue⟩
  let : Finite (Selmer.Sel₂ x) := Selmer.finite hx.1
  let : Fintype (Selmer.Sel₂ x) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin, size hx,
    ← Nat.card_eq_fintype_card]
  exact Selmer.Descent.upper_orbit_count hx.1 (UpperBound.separate_of_distinct hx.2.1)

end TwoMarked.Mask

#print axioms TwoMarked.Mask.sound
#print axioms TwoMarked.Mask.ordinary
#print axioms TwoMarked.Mask.strict_size
