import SDetect
import SHit
import QRHit
import SProbes

/-!
# Selecting the testing places

A rational centre needs a single large translation. An anti-invariant
centre or a transferred derivative must be detected simultaneously
with a Selmer class. Both cases give a twisted cocycle, and its order
on the relevant squares agrees with the translation order of a division
of the centre.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve
open private square_ker from QRHit

variable {E : ShortCurve} {H : Subgroup GQ} [H.Normal] {χ : GQ →* ℤˣ}
  {m L ℓ j p : ℕ} [Fact p.Prime] {δ : H →* Multiplicative (ZMod (p+1))}
  {z r : GQ → Tate.Points E.model} {A U : Tate.Points E.model}

theorem derivative_comparison (hχ : ∀ h : H, χ h = 1)
    (hd : Rotation H χ p δ) (f : TestMap E m χ z)
    (hU : ∀ h : H, δ h = 1 → z h = U - Tate.act E.model h U)
    (hA : ∀ h : H, δ h = 1 → Tate.act E.model h A = A)
    (x : GQ) (hx : x ∈ H) (qx : Quiet E m x) (hcc : χ cc = -1) :
    let g := cc*x
    addOrderOf (Tate.act E.model (g*g) U - U) = addOrderOf (z (g*g)) ∧
    ∀ u : GQ, Tate.act E.model (u*(g*g)*u⁻¹) A = A ∧
      addOrderOf (Tate.act E.model (u*(g*g)*u⁻¹) U - U) =
      addOrderOf (Tate.act E.model (g*g) U - U) := by
  obtain ⟨h,he,hk⟩ := square_ker hcc hd x hx
  have he' (t : H) (ht : δ t = 1) :
      addOrderOf (Tate.act E.model t U - U) = addOrderOf (z t) := by
    rw [hU t ht,← neg_sub (Tate.act E.model t U),addOrderOf_neg]
  dsimp only
  rw [← he]
  refine ⟨he' h hk, fun u => ?_⟩
  let t : H := ⟨u * h.val * u⁻¹, (inferInstance : H.Normal).conj_mem _ h.property _⟩
  have ht : δ t = 1 := by
    apply Multiplicative.toAdd.injective
    have hd' := hd.2.1 u⁻¹ h
    simp only [inv_inv,hk,show (1 : Multiplicative (ZMod (p+1))).toAdd = 0 from rfl,smul_zero] at hd'
    exact hd'
  have ha : Quiet E m h := he.symm ▸ qx.ccsq
  exact ⟨hA t ht, (he' t ht).trans ((f.conjugate_order ha (hχ h) u).trans (he' h hk).symm)⟩


def opposite (E : ShortCurve) (χ : GQ →* ℤˣ) (U : Tate.Points E.model)
    (g : GQ) : Tate.Points E.model :=
  (χ g : ℤ) • Tate.act E.model g U - U

theorem opposite_test (hU : m • U = A)
    (ha : ∀ g : GQ, Tate.act E.model g A = (χ g : ℤ) • A) :
    TestMap E m χ (opposite E χ U) := by
  constructor
  · intro g h
    simp only [opposite, Tate.act_mul, map_sub, map_zsmul, map_mul, Units.val_mul, mul_smul,
      zsmul_sub]
    abel
  · intro g
    unfold opposite
    rw [nsmul_sub, smul_comm m, ← map_nsmul, hU, ha, ← mul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, sub_self]

theorem opposite_comparison (ha : ∀ g : GQ, Tate.act E.model g A = (χ g : ℤ) • A)
    (f : TestMap E m χ (opposite E χ U)) (x : GQ) (qx : Quiet E m x) :
    let g := cc*x
    addOrderOf (Tate.act E.model (g*g) U - U) = addOrderOf (opposite E χ U (g*g)) ∧
    ∀ u : GQ, Tate.act E.model (u*(g*g)*u⁻¹) A = A ∧
      addOrderOf (Tate.act E.model (u*(g*g)*u⁻¹) U - U) =
      addOrderOf (Tate.act E.model (g*g) U - U) := by
  let g := cc*x
  have he : χ (g*g) = 1 := by rw [map_mul, Int.units_mul_self]
  have hu (u : GQ) : χ (u*(g*g)*u⁻¹) = 1 := by rw [map_mul,map_mul,he,map_inv,mul_one,mul_inv_cancel]
  dsimp only
  constructor
  · rw [opposite,he,Units.val_one,one_smul]
  intro u
  refine ⟨by rw [ha,hu,Units.val_one,one_smul],?_⟩
  have h := f.conjugate_order qx.ccsq he u
  rwa [opposite,opposite,he,hu,Units.val_one,one_smul,one_smul] at h

theorem both_probes [hp : Fact ℓ.Prime] (ho : IsOpen (H : Set GQ))
    (hχ : ∀ h : H, χ h = 1) (hcc : χ cc = -1) (hz : Sel E (ℓ^j) z)
    (f : TestMap E (ℓ^j) χ r) (hU : (ℓ^j : ℕ) • U = A)
    (ha : ∀ x ∈ H, Quiet E (ℓ^j) x →
      let g := cc*x
      addOrderOf (Tate.act E.model (g*g) U - U) = addOrderOf (r (g*g)) ∧
      ∀ u : GQ, Tate.act E.model (u*(g*g)*u⁻¹) A = A ∧
        addOrderOf (Tate.act E.model (u*(g*g)*u⁻¹) U - U) =
        addOrderOf (Tate.act E.model (g*g) U - U))
    {C D : ℕ}
    (h : ∃ x ∈ H, Quiet E (ℓ^j) x ∧ ℓ^j ∣ C * addOrderOf (z (cc*x*(cc*x))))
    (h' : ∃ y ∈ H, Quiet E (ℓ^j) y ∧ ℓ^j ∣ D * addOrderOf (r (cc*y*(cc*y))))
    (N : ℕ) :
    ∃ q > N, q.Prime ∧ ¬ q ∣ ℓ^j ∧ Inert E χ (ℓ^j) q ∧
      Tate.act E.model (frob q * frob q) A = A ∧
      (ℓ^j ∣ C * addOrderOf (z (frob q * frob q))) ∧
      (ℓ^j ∣ D * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  obtain ⟨x,hx,qx,hx'⟩ := h
  obtain ⟨y,hy,qy,hy'⟩ := h'
  obtain ⟨t,ht,qt,hr,hs⟩ := detect_both hp.out hχ f hz.test hx qx hy qy hx' hy'
  obtain ⟨he,hg⟩ := ha t ht qt
  rw [← he] at hs
  exact second_primes E j χ hcc H ho hχ z hz.test hz.lc A U hU t ht qt hg hr hs N

theorem first_probe [hp : Fact ℓ.Prime] (ho : IsOpen (H : Set GQ))
    (hχ : ∀ h : H, χ h = 1) (hcc : χ cc = -1)
    (Y : E.model.toAffine.Point) (hU : (ℓ^j : ℕ) • U = Tate.rational E.model Y)
    {C : ℕ} (ctl : Control E (ℓ^j) C) (rot : Rotates E (ℓ^j) L)
    (θ : E.model.toAffine.Point →+ ℤ) (N : ℕ) :
    ∃ q > N, q.Prime ∧ ¬ q ∣ ℓ^j ∧ Inert E χ (ℓ^j) q ∧
      ℓ^j ∣ (C * (θ Y).natAbs * H.index * L) *
        addOrderOf (Tate.act E.model (frob q * frob q) U - U) := by
  obtain ⟨g,qg,hd⟩ := rational_measure hp.out ctl Y U hU θ
  have f := rational_test hU
  obtain ⟨x,hx,qx,h⟩ := detect rot (fun _ : H => rfl) f qg rfl hd
  have hc : IsLocallyConstant (rationalCocycle E U) :=
    (Tate.act_locallyConstant E.model U).comp (fun P => P - U)
  obtain ⟨q,hq,hp',hm,hi,u,_,hqu,_⟩ := prime_power_hit E j χ hcc H ho hχ _ f hc U x hx qx N
  refine ⟨q,hq,hp',hm,hi,?_⟩
  change ℓ^j ∣ _ * addOrderOf (rationalCocycle E U _)
  rw [hqu, f.conjugate_order qx.ccsq rfl]
  exact h

#print axioms derivative_comparison
#print axioms opposite_test
#print axioms both_probes
#print axioms first_probe
end PrimeTwists.ShaProof
