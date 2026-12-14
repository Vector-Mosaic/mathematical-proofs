import QRSelect
import QRChebotarev

/-!
# Detection of a rational point and a first derivative at the same prime

The square of a lift of conjugation in the specified coset fixes the
first centre. Its action on a division of that centre is measured by
the twisted cocycle. The first inertia element supplies a large value
without disturbing the rational Kummer coordinate.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {H : Subgroup GQ} [H.Normal] {χ : GQ →* ℤˣ}
  {p j : ℕ} [Fact p.Prime] {δ : H →* Multiplicative (ZMod (p+1))}
  {z : GQ → Tate.Points E.model} {A U : Tate.Points E.model}

set_option maxHeartbeats 800000 in
private theorem square_ker (hcc : χ cc = -1) (hd : Rotation H χ p δ)
    (x : GQ) (hx : x ∈ H) :
    ∃ h : H, h.val = cc*x*(cc*x) ∧ δ h = 1 := by
  let u : H := ⟨x,hx⟩
  let t : H := ⟨cc⁻¹ * x * cc, (inferInstance : H.Normal).conj_mem' x hx cc⟩
  have ht : (δ t).toAdd = -(δ u).toAdd := by
    simpa only [hcc,Units.val_neg,Units.val_one,neg_one_zsmul] using hd.2.1 cc u
  refine ⟨t*u,?_,?_⟩
  · change cc⁻¹*x*cc*x = cc*x*(cc*x)
    have he : cc⁻¹ = cc := inv_eq_of_mul_eq_one_right (Tate.conjugation_squared Tate.embedding)
    rw [he,mul_assoc (cc*x)]
  · apply Multiplicative.toAdd.injective
    rw [map_mul,toAdd_mul,ht,neg_add_cancel]
    rfl

private theorem signed_centre (hχ : ∀ h : H, χ h = 1)
    (hd : Rotation H χ p δ) (f : TestMap E (2^j) χ z)
    (hU : ∀ h : H, δ h = 1 → z h = U - Tate.act E.model h U)
    (hA : ∀ h : H, δ h = 1 → Tate.act E.model h A = A)
    (x : GQ) (hx : x ∈ H) (qx : Quiet E (2^j) x) (hcc : χ cc = -1) :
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
  have ha : Quiet E (2^j) h := he.symm ▸ qx.ccsq
  exact ⟨hA t ht, (he' t ht).trans ((f.conjugate_order ha (hχ h) u).trans (he' h hk).symm)⟩

/-- Output conditions on the Frobenius and the torsion in either prime choice. -/
def InertTest (E : ShortCurve) (χ : GQ →* ℤˣ) (j q : ℕ) : Prop :=
  χ (frob q) = -1 ∧
  (∃ u : GQ, ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
    Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X) ∧
  Nat.card {X : Tate.Points E.model // (2 ^ j : ℕ) • X = 0 ∧
    Tate.act E.model (frob q) X = X} ≤ 2 * 2 ^ j

omit [H.Normal] in
private theorem in_coset (hχ : ∀ h : H, χ h = 1) (hcc : χ cc = -1)
    (q : ℕ) (u : GQ) (hu : (u*cc*u⁻¹)⁻¹ * frob q ∈ H) : χ (frob q) = -1 := by
  have he := hχ ⟨_,hu⟩
  change χ ((u*cc*u⁻¹)⁻¹ * frob q) = 1 at he
  rw [map_mul,map_inv,inv_mul_eq_one] at he
  rw [← he,map_mul,map_mul,map_inv,mul_comm (χ u),mul_assoc,mul_inv_cancel,mul_one,hcc]

theorem rational_prime (E : ShortCurve) (H : Subgroup GQ) [H.Normal] (ho : IsOpen (H : Set GQ))
    (hχ : ∀ h : H, χ h = 1) (hcc : χ cc = -1) (j : ℕ)
    (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (2 ^ j : ℕ) • T = Tate.rational E.model R)
    {x : GQ} (hx : x ∈ H) (qx : Quiet E (2^j) x)
    {C : ℕ} (hr : 2^j ∣ C * addOrderOf (rationalCocycle E T (cc*x*(cc*x)))) (N : ℕ) :
    ∃ q > N, q.Prime ∧ q ≠ 2 ∧ InertTest E χ j q ∧
      2^j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) T - T) := by
  have f := rational_test hT
  obtain ⟨q,hq,hq',h₂,⟨u,hu,he⟩,hc,-,hd,-⟩ := second_primes E j H ho R T hT _ T hT
    (cc*x) (by rwa [inv_mul_cancel_left]) (fun X hX => by rw [Tate.act_mul,qx X hX])
    (fun u => ⟨Tate.act_rational _ _ _, f.conjugate_order qx.ccsq rfl u⟩) hr hr N
  exact ⟨q,hq,hq',h₂,⟨in_coset hχ hcc q u hu,⟨u,he⟩,hc⟩,hd⟩

theorem combined_prime (H : Subgroup GQ) [H.Normal] (ho : IsOpen (H : Set GQ))
    (hχ : ∀ h : H, χ h = 1) (hcc : χ cc = -1)
    {δ : H →* Multiplicative (ZMod (p+1))} (hd : Rotation H χ p δ)
    (j : ℕ) (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (2 ^ j : ℕ) • T = Tate.rational E.model R)
    (A U : Tate.Points E.model) (hu : (2 ^ j : ℕ) • U = A)
    (f : TestMap E (2^j) χ z)
    (hU : ∀ h : H, δ h = 1 → z h = U - Tate.act E.model h U)
    (hA : ∀ h : H, δ h = 1 → Tate.act E.model h A = A)
    {x : GQ} (hx : x ∈ H) (qx : Quiet E (2^j) x)
    {C : ℕ} (hr : 2^j ∣ C * addOrderOf (rationalCocycle E T (cc*x*(cc*x))))
    (y : H) (qy : Quiet E (2^j) y) (hy : Tate.act E.model y T = T)
    {D : ℕ} (hz : 2^j ∣ D * addOrderOf (z y)) (N : ℕ) :
    ∃ q > N, q.Prime ∧ q ≠ 2 ∧ InertTest E χ j q ∧
      Tate.act E.model (frob q * frob q) A = A ∧
      (2^j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) T - T)) ∧
      (2^j ∣ D * 32 * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  obtain ⟨t,ht,qt,he,hy'⟩ := TestMap.join hχ f (rational_test hT) hx qx y.property qy
    (sub_eq_zero.mpr hy)
  obtain ⟨ha,hg⟩ := signed_centre hχ hd f hU hA t ht qt hcc
  have hd' : 2^j ∣ D * 32 * addOrderOf (Tate.act E.model (cc*t*(cc*t)) U - U) := by
    rw [ha,mul_assoc]
    exact hz.trans (Nat.mul_dvd_mul_left D hy')
  rw [← he] at hr
  obtain ⟨q,hq,hq',h₂,⟨u,hcos,ht'⟩,hc,hs,h₁,h₂'⟩ := second_primes E j H ho R T hT A U hu
    (cc*t) (by rwa [inv_mul_cancel_left]) (fun X hX => by rw [Tate.act_mul,qt X hX])
    hg hr hd' N
  exact ⟨q,hq,hq',h₂,⟨in_coset hχ hcc q u hcos,⟨u,ht'⟩,hc⟩,hs,h₁,h₂'⟩

#print axioms rational_prime
#print axioms combined_prime
end PrimeTwists.Descent
