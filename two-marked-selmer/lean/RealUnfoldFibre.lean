import RealUnfoldLabels

/-! # Real packet fibres
Each effective transformation of one tensor into a specified point
has eight lifts. Its effective multiplicity is the stabilizer order. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit Covolume RealCount

abbrev Stab (B : Tensor) := MulAction.stabilizer (G ℝ) B

lemma act_eq (x : Packet) (B : Tensor) :
    packetAction B x = cover x • B := (project_smul _ _).symm

theorem packet_card (B : Tensor) (g : G ℝ)
    (h : 0 < Nat.card (Stab B)) :
    Nat.card {x : Packet // packetAction B x = g • B} = 8 * Nat.card (Stab B) := by
  let S := ↥(Stab B)
  let F (h : S) := {x : Packet // cover x = g * h.val}
  have hf (s) : Nat.card (F s) = 8 := real_lifts _
  let f : (Σ s : S, F s) → {x : Packet // packetAction B x = g • B} :=
    fun ⟨s,x,hx⟩ => ⟨x,by rw [act_eq,hx,mul_smul,MulAction.mem_stabilizer_iff.mp s.property]⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨s,x,hx⟩ ⟨t,y,hy⟩ hxy
      have hxy' : x = y := congrArg Subtype.val hxy
      subst y
      have hst : s = t := Subtype.ext (mul_left_cancel (hx.symm.trans hy))
      subst t
      rfl
    · rintro ⟨x,hx⟩
      rw [act_eq] at hx
      let s : S := ⟨g⁻¹ * cover x, MulAction.mem_stabilizer_iff.mpr (by
        rw [mul_smul, hx, inv_smul_smul])⟩
      exact ⟨⟨s,x,(mul_inv_cancel_left g (cover x)).symm⟩,rfl⟩
  have : Finite S := Nat.finite_of_card_ne_zero h.ne'
  let _ : Fintype S := Fintype.ofFinite _
  have : ∀ s, Finite (F s) := fun s => Nat.finite_of_card_ne_zero (by rw [hf]; decide)
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_sigma]
  change (∑ s : S, Nat.card (F s)) = 8 * Nat.card S
  simp only [hf, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, mul_comm]

namespace Branch
variable {U : Set Tensor} (b : Branch U)

def image : Set Tensor := {B | ∃ a ∈ b.A, ∃ g : G ℝ, g • b.σ a = B}

def fibre (B : Tensor) : Set (Labels × Packet) :=
  {q | q.1 ∈ b.A ∧ packetAction (b.σ q.1) q.2 = B}

def Separate : Prop :=
  ∀ a ∈ b.A, ∀ c ∈ b.A, ∀ g : G ℝ, g • b.σ a = b.σ c → a = c

def Stabilizers : Prop := ∀ a ∈ b.A, Nat.card (Stab (b.σ a)) = b.e

theorem subset : b.image ⊆ U := by
  rintro _ ⟨a,ha,g,rfl⟩
  obtain ⟨x,rfl⟩ := cover_surjective g
  rw [← act_eq]
  exact b.maps a ha x

theorem fibre_card (hs : b.Separate) (he : b.Stabilizers) {B : Tensor} (hB : B ∈ b.image) :
    (b.fibre B).ncard = 8 * b.e := by
  obtain ⟨a,ha,g,rfl⟩ := hB
  rw [← he a ha, ← packet_card _ _ (by rw [he a ha]; exact b.pos)]
  symm
  rw [← Nat.card_coe_set_eq]
  let f : {x : Packet // packetAction (b.σ a) x = g • b.σ a} → ↥(b.fibre (g • b.σ a)) :=
    fun x => ⟨(a,x.val),ha,x.property⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · exact fun x y h => Subtype.ext (congrArg (fun q => (Subtype.val q).2) h)
  · rintro ⟨⟨c,x⟩,hc,hx⟩
    change packetAction (b.σ c) x = g • b.σ a at hx
    have hca : c = a := hs c hc a ha (g⁻¹ * cover x) (by
      rw [mul_smul,← act_eq,hx,inv_smul_smul])
    subst c
    exact ⟨⟨x,hx⟩,rfl⟩

theorem fibre_count (hs : b.Separate) (he : b.Stabilizers) (B : Tensor) :
    ((b.fibre B).encard : ℝ≥0∞) = b.image.indicator (fun _ => (8 : ℝ≥0∞) * b.e) B := by
  by_cases hB : B ∈ b.image
  · have hc := b.fibre_card hs he hB
    have hp := b.pos
    have hf := finite_of_ncard_ne_zero (hc.trans_ne (by positivity))
    rw [← hf.cast_ncard_eq, hc,ENat.toENNReal_coe,indicator_of_mem hB]
    norm_num
  · have hf : b.fibre B = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨a,x⟩ ⟨ha,hx⟩
      exact hB ⟨a,ha,cover x,(act_eq x _).symm.trans hx⟩
    rw [hf,encard_empty,ENat.toENNReal_zero,indicator_of_notMem hB]

end Branch
end TwoMarked.RealUnfold
