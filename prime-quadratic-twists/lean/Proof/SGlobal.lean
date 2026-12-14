import SGlobalSize

/-!
# A two-prime bound for Selmer classes at arbitrary level

Correct the point-valued cocycle to a torsion cocycle. Its reduction on
inertia is unchanged. The uniform local multiplier and the subgroup index
make the auxiliary class Kummer away from the two primes. If the primes
coincide, no vanishing assumption on the Selmer class is needed.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent TauCeti TauCeti.ContCohomology ValuativeRel
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

private theorem order_loss {A : Type*} [AddCommGroup A] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {x : A} (hx : m • x = 0) :
    addOrderOf x ≤ n * addOrderOf (n • x) := by
  have hd : addOrderOf (n • x) ∣ m := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, hx, smul_zero]
  apply Nat.le_of_dvd (Nat.mul_pos hn (Nat.pos_of_dvd_of_pos hd hm))
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm, mul_smul, addOrderOf_nsmul_eq_zero]

attribute [-instance] DivisionRing.toRatAlgebra in
section

private theorem at_completion {E : ShortCurve} {b : ℕ}
    (hb : UniformAt E.model b) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (max 4 ((E.model⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation
      𝒪[v.adicCompletion ℚ])).factorial ∣ b := by
  have ha : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v =
      (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) := Subsingleton.elim _ _
  rw [ha]
  exact hb v


private theorem auxiliary_local {E : ShortCurve} {m p q : ℕ}
    {z : GQ → Tate.Points E.model} (hz : Sel E m z) (hk : p ≠ q → hz.Killed p)
    {H : Subgroup GQ} [H.Normal] {b : ℕ} (hb : UniformAt E.model b)
    {w : GQ → Tate.Points E.model}
    (hother : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ p → r ≠ q → ∀ h : H, Inr r h → w h = 0)
    (u : GQ → Tate.Points E.model) (hu : IsLocallyConstant u)
    (hc : ∀ g h, u (g*h) = u g + Tate.act E.model g (u h)) (hu₀ : ∀ g, m • u g = 0)
    (hU : ∃ U, ∀ g, u g = w g - (Tate.act E.model g U - U))
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hv₀ : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = q)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ v₀) :
    E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor) = 0 ∨
    E.model.torsionRes (placesQ v) m ((b * H.index) • globalClass E.model m u hu hc hu₀) ∈
      ((E.model⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hz.pos.ne').isUnit).range := by
  let r := (Rat.HeightOneSpectrum.primesEquiv v).1
  have : Fact r.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have hrq : r ≠ q := fun h => hv
    (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h.trans hv₀.symm)))
  by_cases hr : r = p
  · exact Or.inl (hk (hr ▸ hrq) v hr)
  right
  refine all_local E.model m hz.pos u hu hc hu₀ w hU H (dvd_refl _) v (placesQ v)
    (fun g hg hgH => ?_) (at_completion (E := E) hb v)
  exact hother r hr hrq ⟨_,hgH⟩ ((Classical.choose_spec places v).2.1 g hg)


/-- The first prime p is allowed as an extra ramification prime if the
Selmer class vanishes there. Take p = q for the one-prime bound. -/
theorem sel_bound (E : ShortCurve) (m p q : ℕ) [Fact q.Prime] (hq : ¬ q ∣ m)
    {z : GQ → Tate.Points E.model} (hz : Sel E m z) (hk : p ≠ q → hz.Killed p)
    (t : Fibre E q) (ht : UnramRed t)
    (H : Subgroup GQ) [H.Normal] (ho : IsOpen (H : Set GQ))
    (b : ℕ) (hb : UniformAt E.model b) (hb0 : b ≠ 0)
    {χ : GQ →* ℤˣ} (hin : Inert E χ m q)
    (ι : H) (hi : Inr q ι) (hzi : z ι = 0)
    (w : GQ → Tate.Points E.model) (hw : IsLocallyConstant w)
    (hc : ∀ x y, w (x*y) = w x + Tate.act E.model x (w y))
    (β : Tate.Points E.model) (hβ : ∀ g, m • w g = Tate.act E.model g β - β)
    (hother : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ p → r ≠ q → ∀ h : H, Inr r h → w h = 0) :
    addOrderOf (z (frob q * frob q)) ^ 2 * addOrderOf (t.red (w ι)) ≤
      2 * (b * H.index) * (2 * m) ^ 2 := by
  obtain ⟨v₀,hv₀⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).1 = q :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨q,Fact.out⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)⟩
  obtain ⟨U,hU⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective
    (Nat.cast_ne_zero.mpr hz.pos.ne') β
  change m • U = β at hU
  let u := fun g => w g - (Tate.act E.model g U - U)
  have hu : IsLocallyConstant u := hw.sub (kummer_lc E.model U)
  have huc (x y : GQ) : u (x*y) = u x + Tate.act E.model x (u y) := by
    simp only [u, hc, Tate.act_mul, map_sub]
    abel
  have hu₀ (g : GQ) : m • u g = 0 := by
    rw [show u g = _ from rfl, nsmul_sub, hβ, nsmul_sub, ← map_nsmul, hU, sub_self]
  have hr : t.red (w ι) = t.red (u ι) := by
    simp only [u, map_sub, ht ι hi, sub_self, sub_zero]
  have ha := auxiliary_local hz hk hb hother u hu huc hu₀ ⟨U,fun _ => rfl⟩ v₀ hv₀
  have hp := hz.product_le u hu huc hu₀ (b * H.index) v₀ hv₀ hq ha t ht hin ι hi hzi
  have : H.FiniteIndex := by
    let : DiscreteTopology (GQ ⧸ H) := QuotientGroup.discreteTopology ho
    have : Finite (GQ ⧸ H) := finite_of_compact_of_discrete
    exact H.finiteIndex_of_finite_quotient
  have hind : 0 < H.index := Subgroup.index_pos
  let N := 2 * (b * H.index)
  have ho' := order_loss hz.pos (n := N) (by unfold N; positivity)
    (x := t.red (u ι)) (by rw [← map_nsmul, hu₀, map_zero])
  rw [hr]
  refine (Nat.mul_le_mul_left _ ho').trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left N hp

#print axioms sel_bound

end
end PrimeTwists.ShaProof
