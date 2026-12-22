import GlueAction

/-! # The exact multiplicity of all charts over one local orbit

Multiplying by one representative per integralizing coset, the compact
group charts cover the entire preimage of the integral tensors exactly
once. At each integral tensor in that orbit, the fibre is the full local
stabilizer translated by any one transporter.
-/
noncomputable section
open TwoMarked.Orbit
namespace TwoMarked.Glue

variable {p : ℕ} [Fact p.Prime] {U : Type}

def rep (q : LocalCoset p) : G ℚ_[p] := Quotient.out q

@[simp] theorem class_rep (q : LocalCoset p) : localClass (rep q) = q := Quotient.out_eq q

theorem class_left (k : ↥(K p)) (u : G ℚ_[p]) : localClass (k.val * u) = localClass u := by
  symm
  rw [localClass_eq_iff,mul_inv_cancel_right]
  exact k.property

namespace Packet

variable (E : U ≃ ↥(K p)) {Q : Set (LocalCoset p)}

/-- The left factor ranges over K via any atlas, the right factor is
a fixed transformation taking a representative to an integral tensor. -/
def point (q : ↥Q) (u : U) : G ℚ_[p] := (E u).val * rep q.val

@[simp] theorem point_class (q : ↥Q) (u : U) : localClass (point E q u) = q.val := by
  rw [point,class_left,class_rep]

theorem point_injective : Function.Injective (fun t : ↥Q × U => point E t.1 t.2) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ (he : point E q u = point E r v)
  have h : q = r := Subtype.ext (by rw [← point_class E q u,he,point_class])
  subst r
  exact Prod.ext rfl (E.injective (Subtype.ext (mul_right_cancel he)))

theorem point_mem_iff (g : G ℚ_[p]) :
    (∃ t : ↥Q × U, point E t.1 t.2 = g) ↔ localClass g ∈ Q := by
  constructor
  · rintro ⟨⟨q,u⟩,rfl⟩
    exact (point_class E q u).symm ▸ q.property
  · intro hg
    let r := rep (localClass g)
    have hr : g * r⁻¹ ∈ K p := localClass_eq_iff.mp (class_rep (localClass g))
    obtain ⟨u,hu⟩ := E.surjective ⟨_,hr⟩
    refine ⟨(⟨_,hg⟩,u),?_⟩
    change (E u).val * r = g
    rw [hu, Subtype.coe_mk, inv_mul_cancel_right]

variable {B C : Mat ℚ_[p]}

theorem point_integral (h : choices B = Q) (q : ↥Q) (u : U) :
    LocalLift.integral (point E q u • B) := by
  rw [← mem_choices, h, point_class]
  exact q.property

/-- A chart fibre, with the label held fixed. -/
def fixedFibre (E : U ≃ ↥(K p)) (Q : Set (LocalCoset p)) (B C : Mat ℚ_[p]) : Set (↥Q × U) :=
  {t | point E t.1 t.2 • B = C}

theorem fixed_nonempty (h : choices B = Q) :
    (fixedFibre E Q B C).Nonempty ↔ LocalLift.integral C ∧ ∃ g : G ℚ_[p], g • B = C := by
  constructor
  · rintro ⟨t,(he : point E t.1 t.2 • B = C)⟩
    exact ⟨he ▸ point_integral E h _ _, _, he⟩
  · rintro ⟨hC,g,hg⟩
    have hm : localClass g ∈ Q := by rw [← h,mem_choices,hg]; exact hC
    obtain ⟨t,ht⟩ := (point_mem_iff E g).mpr hm
    exact ⟨t,show point E t.1 t.2 • B = C by rw [ht,hg]⟩

def fixed_equiv (h : choices B = Q) (hC : LocalLift.integral C)
    {g : G ℚ_[p]} (hg : g • B = C) : ↥(fixedFibre E Q B C) ≃ Stab B :=
  Equiv.ofBijective (fun t => ⟨g⁻¹ * point E t.val.1 t.val.2,
    MulAction.mem_stabilizer_iff.mpr
      (by rw [mul_smul,show point E t.val.1 t.val.2 • B = C from t.property,← hg,inv_smul_smul])⟩)
    (by
      constructor
      · exact fun _ _ he => Subtype.ext (point_injective E
          (mul_left_cancel (congrArg Subtype.val he)))
      · intro v
        have hv : (g * v.val) • B = C := by
          rw [mul_smul,MulAction.mem_stabilizer_iff.mp v.property,hg]
        have hm : localClass (g * v.val) ∈ Q := by rw [← h,mem_choices,hv]; exact hC
        obtain ⟨t,ht⟩ := (point_mem_iff E _).mpr hm
        refine ⟨⟨t,show point E t.1 t.2 • B = C by rw [ht,hv]⟩,Subtype.ext ?_⟩
        change g⁻¹ * point E t.1 t.2 = v.val
        rw [ht,inv_mul_cancel_left])

end Packet
end TwoMarked.Glue

