import GlueTranslate

/-!
# The local stabilizer acts on the integral cosets

The orbits of the right action correspond to tensor orbits by the compact
subgroup. No freeness of the local action is needed.
-/

open TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

variable {p : ℕ} [Fact p.Prime]
variable {B : Mat ℚ_[p]}

abbrev Stab (B : Mat ℚ_[p]) := ↥(MulAction.stabilizer (G ℚ_[p]) B)

def transporter (q : choices B) : G ℚ_[p] := Quotient.out q.val

theorem transporter_class (q : choices B) : localClass (transporter q) = q.val :=
  Quotient.out_eq _

theorem transporter_integral (q : choices B) : LocalLift.integral (transporter q • B) :=
  mem_choices.mp (by rw [transporter_class]; exact q.property)

def act (h : Stab B) (q : choices B) : choices B :=
  ⟨localClass (transporter q * h.val⁻¹), mem_choices.mpr (by
    rw [mul_smul, show h.val⁻¹ • B = B from MulAction.mem_stabilizer_iff.mp
      ((MulAction.stabilizer (G ℚ_[p]) B).inv_mem h.property)]
    exact transporter_integral q)⟩

theorem act_eq (h : Stab B) (q : choices B) :
    (act h q).val = localMul h.val⁻¹ q.val := by
  rw [← transporter_class q,localMul_mk]
  rfl

theorem localMul_assoc (g h : G ℚ_[p]) (q : LocalCoset p) :
    localMul g (localMul h q) = localMul (h*g) q := by
  obtain ⟨u,rfl⟩ := Quotient.exists_rep q
  change localClass (u*h*g) = localClass (u*(h*g))
  rw [mul_assoc]

scoped instance stabAction (B : Mat ℚ_[p]) : MulAction (Stab B) ↥(choices B) where
  smul := act
  one_smul q := by
    apply Subtype.ext
    change localClass (transporter q * (1 : G ℚ_[p])⁻¹) = _
    rw [inv_one,mul_one,transporter_class]
  mul_smul g h q := by
    apply Subtype.ext
    change (act (g*h) q).val = (act g (act h q)).val
    simp only [act_eq,localMul_assoc,Subgroup.coe_mul,mul_inv_rev]

theorem act_class (h : Stab B) (q : choices B) :
    (h • q : choices B).val = localClass (transporter q * h.val⁻¹) := rfl

/-- Right stabilizer orbits are exactly compact tensor orbits. -/
theorem act_orbit_iff (q r : choices B) :
    (∃ h : Stab B, h • r = q) ↔
      ∃ k ∈ K p, k • transporter r • B = transporter q • B := by
  constructor
  · rintro ⟨h,he⟩
    have hc : localClass (transporter r * h.val⁻¹) = localClass (transporter q) := by
      rw [← act_class,he,transporter_class]
    have hm := localClass_eq_iff.mp hc
    rw [mul_inv_rev,inv_inv,← mul_assoc] at hm
    exact ⟨_,hm,by rw [mul_smul,inv_smul_smul,mul_smul,
      MulAction.mem_stabilizer_iff.mp h.property]⟩
  · rintro ⟨k,hk,he⟩
    have hs : (transporter q)⁻¹ * k * transporter r ∈ MulAction.stabilizer (G ℚ_[p]) B := by
      rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,he,inv_smul_smul]
    refine ⟨⟨_,hs⟩,Subtype.ext ?_⟩
    rw [act_class, ← transporter_class q, localClass_eq_iff, mul_inv_rev,inv_inv]
    change transporter q * ((transporter q)⁻¹ * k * transporter r * (transporter r)⁻¹) ∈ _
    rwa [mul_inv_cancel_right,mul_inv_cancel_left]

theorem act_fix_iff (h : Stab B) (q : choices B) :
    h • q = q ↔ transporter q * h.val * (transporter q)⁻¹ ∈ K p := by
  rw [← Subtype.val_inj, act_class, ← transporter_class q,
    localClass_eq_iff,mul_inv_rev,inv_inv, ← mul_assoc]

end TwoMarked.Glue
