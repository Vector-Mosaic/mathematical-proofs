import SBBase

/-!
# Simultaneous detection at a prime power

On the common kernel of the linear action and the two characters the
cocycles are additive. Squaring a lift of complex conjugation projects to
one eigenspace for each signed action. Rotation, then the total ordering
of the divisors of a prime power, let us make both projections large at
the same element.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {g : GQ} {χ : GQ →* ℤˣ} {z : GQ → Tate.Points E.model}

private theorem project {m L : ℕ} (hrot : Rotates E m L) (f : TestMap E (m) χ z)
    {H : Subgroup GQ} [H.Normal] (hχ : ∀ h : H, χ h = 1)
    (hg : g ∈ H) (a : Quiet E (m) g) :
    ∃ u : GQ, addOrderOf (z g) ∣
      L * addOrderOf (z (cc * (u*g*u⁻¹) * (cc * (u*g*u⁻¹)))) := by
  obtain ⟨u,hu⟩ := hrot _ (f.torsion g) (χ cc)
  refine ⟨u,?_⟩
  rw [f.norm (a.conj u) (hχ ⟨_,(inferInstance : H.Normal).conj_mem g hg u⟩),
    f.conjugate a (hχ ⟨g,hg⟩),map_zsmul,smul_comm (χ cc : ℤ),← zsmul_add]
  rcases Int.units_eq_one_or (χ u) with he|he <;> simpa only [he, Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul, addOrderOf_neg] using hu

private theorem pair_order {A : Type*} [AddCommGroup A] {ℓ j : ℕ} (hℓ : ℓ.Prime) (x y : A)
    (hx : (ℓ^j : ℕ) • x = 0) (hy : (ℓ^j : ℕ) • y = 0) :
    addOrderOf y ∣ addOrderOf x ∨ addOrderOf y ∣ addOrderOf (x+y) := by
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hℓ).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow hℓ).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (ℓ^j : ℕ) • (x+y) = 0 by rw [smul_add,hx,hy,zero_add]))
  rcases le_total r s with h|h
  · right
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf x ∣ addOrderOf (x+y) by
      rw [hr,hs]; exact pow_dvd_pow _ h)
    have ha := addOrderOf_nsmul_eq_zero (x+y)
    rw [smul_add,hd,zero_add] at ha
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  left
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf (x+y) ∣ addOrderOf x by
    rw [hr,hs]; exact pow_dvd_pow _ h)
  rw [smul_add,addOrderOf_nsmul_eq_zero,zero_add] at hd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd

variable {H : Subgroup GQ} [H.Normal] {m L : ℕ}

theorem detect (hrot : Rotates E m L) (hχ : ∀ h : H, χ h = 1)
    (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1)
    {C : ℕ} (h : m ∣ C * addOrderOf (z g)) :
    ∃ x ∈ H, Quiet E m x ∧ m ∣ (C * H.index * L) * addOrderOf (z (cc*x*(cc*x))) := by
  have hm := H.pow_index_mem g
  obtain ⟨u,hu⟩ := project hrot f hχ hm (a.pow _)
  refine ⟨_, (inferInstance : H.Normal).conj_mem _ hm u, (a.pow _).conj u, ?_⟩
  apply h.trans
  rw [Nat.mul_assoc C H.index, Nat.mul_assoc C, Nat.mul_assoc H.index]
  apply Nat.mul_dvd_mul_left
  apply dvd_trans _ (Nat.mul_dvd_mul_left H.index hu)
  rw [f.pow a hg, addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm, mul_smul,
    addOrderOf_nsmul_eq_zero]

omit [H.Normal] in
theorem detect_both {ℓ j : ℕ} (hp : ℓ.Prime) (hχ : ∀ h : H, χ h = 1)
    {r : GQ → Tate.Points E.model}
    (f : TestMap E (ℓ^j) χ z) (b : TestMap E (ℓ^j) 1 r)
    {x y : GQ} (hx : x ∈ H) (qx : Quiet E (ℓ^j) x) (hy : y ∈ H) (qy : Quiet E (ℓ^j) y)
    {C D : ℕ} (hr : ℓ^j ∣ C * addOrderOf (r (cc*x*(cc*x))))
    (hz : ℓ^j ∣ D * addOrderOf (z (cc*y*(cc*y)))) :
    ∃ t ∈ H, Quiet E (ℓ^j) t ∧ (ℓ^j ∣ C * addOrderOf (r (cc*t*(cc*t)))) ∧
      (ℓ^j ∣ D * addOrderOf (z (cc*t*(cc*t)))) := by
  by_cases h : ℓ^j ∣ C * addOrderOf (r (cc*y*(cc*y)))
  · exact ⟨y,hy,qy,h,hz⟩
  by_cases k : ℓ^j ∣ D * addOrderOf (z (cc*x*(cc*x)))
  · exact ⟨x,hx,qx,hr,k⟩
  refine ⟨x*y, H.mul_mem hx hy, qx.mul qy, ?_, ?_⟩
  · rw [b.norm_mul qx rfl qy rfl, add_comm]
    rcases pair_order hp _ _ (b.torsion (cc*y*(cc*y))) (b.torsion (cc*x*(cc*x))) with ha|ha
    · exact False.elim (h (hr.trans (Nat.mul_dvd_mul_left _ ha)))
    exact hr.trans (Nat.mul_dvd_mul_left _ ha)
  · rw [f.norm_mul qx (hχ ⟨x,hx⟩) qy (hχ ⟨y,hy⟩)]
    rcases pair_order hp _ _ (f.torsion (cc*x*(cc*x))) (f.torsion (cc*y*(cc*y))) with ha|ha
    · exact False.elim (k (hz.trans (Nat.mul_dvd_mul_left _ ha)))
    exact hz.trans (Nat.mul_dvd_mul_left _ ha)


open Filter
open scoped Topology

/-- Choose the testing place after all the classes to be tested. -/
theorem Sel.unram (h : Sel E m z) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], ∀ g, Inr p g → z g = 0 := by
  have he : z 1 = 0 := by
    have h1 := h.coc 1 1
    rw [mul_one, show Tate.act E.model 1 (z 1) = z 1 from
      WeierstrassCurve.Affine.Point.map_id _] at h1
    exact add_left_cancel (show z 1 + z 1 = z 1 + 0 by rw [add_zero, ← h1])
  have hf := ((IsLocallyConstant.iff_eventually_eq _).mp h.lc 1)
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hf
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hv
  obtain ⟨A,hA⟩ := eventually_inr_mem N.toSubgroup N.isOpen'
  exact ⟨A, fun p hp _ g hg => (show z g = z 1 from hV (hN (hA p hp g hg))).trans he⟩

/-- Transfer a lower bound on the order in the full cohomology group to
any representative obtained by changing the point component. -/
theorem FullOrder.shift {a : ℕ} {U : Tate.Points E.model}
    (h : FullOrder E m z) (d : ℕ) (X : Tate.Points E.model)
    (hc : ∀ g, d • (a • z g + (Tate.act E.model g U - U)) = Tate.act E.model g X - X) :
    m ∣ d * a := by
  apply h _ (X - d • U)
  intro g
  have he := hc g
  rw [smul_add d (a • z g) _, nsmul_sub] at he
  rw [mul_smul, map_sub, map_nsmul, eq_sub_of_add_eq he]
  abel

#print axioms Sel.unram
#print axioms detect
#print axioms detect_both

end PrimeTwists.ShaProof
