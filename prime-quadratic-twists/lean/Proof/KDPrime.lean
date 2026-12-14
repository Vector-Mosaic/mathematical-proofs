import KDSim
import KDFixed
import PrimeTwists.Chebotarev

/-!
# Simultaneous large translations in an arithmetic Frobenius class

At a fixed level the torsion and both division fibres are finite. We
prescribe the action on torsion and the action of the square on the two
fibres in one open neighbourhood. The bounds survive conjugation, since
each original point transforms by a sign and the differences for opposite
division points have equal order.
-/

noncomputable section
namespace PrimeTwists.Descent
open Filter
open scoped Classical Topology WeierstrassCurve

/-- A finite quotient class whose members have a conjugate in the specified
neighbourhood, with the conjugator retained. -/
private theorem class_hit {P : GQ → Prop} (g : GQ) (h : ∀ᶠ x in 𝓝 g, P x) :
    ChebotarevClass fun q => ∃ u : GQ, P (u⁻¹ * frob q * u) := by
  obtain ⟨V,hV,ho,hg⟩ := mem_nhds_iff.mp h
  have hopen : IsOpen ((fun y : GQ => g * y) ⁻¹' V) :=
    ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hopen (by simpa using hg)
  apply OnClass.arithmetic
  refine ⟨1,one_ne_zero,N.toSubgroup,N.isNormal',N.isOpen',
    N.toSubgroup.finiteIndex_of_finite_quotient,g,?_⟩
  rintro q _ _ ⟨u,hu⟩
  have hy : g⁻¹ * (u⁻¹ * frob q * u) ∈ N.toSubgroup := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      N.isNormal'.conj_mem' _ hu u
  have hv : g * (g⁻¹ * (u⁻¹ * frob q * u)) ∈ V := hN hy
  rw [mul_inv_cancel_left] at hv
  exact ⟨u,hV hv⟩

private theorem match_fibre (E : ShortCurve) (j : ℕ) (R : Tate.Points E.model) (g : GQ) :
    ∀ᶠ x in 𝓝 g, ∀ T : Tate.Points E.model, (2 ^ j : ℕ) • T = R →
      Tate.act E.model x T = Tate.act E.model g T := by
  obtain ⟨P,hP⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective
    (n := 2 ^ j) (by norm_num) R
  change (2 ^ j : ℕ) • P = R at hP
  have hf : ∀ᶠ x in 𝓝 g, ∀ v : Kummer.V j,
      Tate.act E.model x (Tate.tors E.model j v + P) =
      Tate.act E.model g (Tate.tors E.model j v + P) :=
    eventually_all.mpr fun v => (IsLocallyConstant.iff_eventually_eq _).mp
      (Tate.act_locallyConstant E.model (Tate.tors E.model j v + P)) g
  filter_upwards [hf] with x hx
  intro T hT
  obtain ⟨v,hv⟩ := (Tate.tors_kernel E.model j (T - P)).mp
    (by rw [nsmul_sub, hT, hP, sub_self])
  simpa only [hv, sub_add_cancel] using hx v

/-- The involution bound applies as soon as Frobenius agrees with a
conjugate of complex conjugation on the finite torsion group. -/
theorem fixed_of_conjugate (E : ShortCurve) (j : ℕ) (g u : GQ)
    (h : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model (u * cc * u⁻¹) X) :
    Nat.card {X : Tate.Points E.model // (2 ^ j : ℕ) • X = 0 ∧ Tate.act E.model g X = X}
      ≤ 2 * 2 ^ j := by
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hs : u * cc * u⁻¹ * (u * cc * u⁻¹) = 1 := by
    rw [mul_assoc (u * cc), mul_assoc u cc u⁻¹, inv_mul_cancel_left, ← mul_assoc,
      mul_assoc u cc, hc,
      mul_one, mul_inv_cancel]
  have hd : (Tate.ρ E.model (u * cc * u⁻¹)).det = -1 := by
    rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Tate.ρ E.model cc).det,
      mul_assoc, ← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one, mul_one]
    exact Tate.determinant E.model 0 Tate.embedding
  have he : (fun X : Tate.Points E.model => (2 ^ j : ℕ) • X = 0 ∧ Tate.act E.model g X = X) =
      (fun X => (2 ^ j : ℕ) • X = 0 ∧ Tate.act E.model (u * cc * u⁻¹) X = X) := by
    funext X
    exact propext (and_congr_right fun hX => by rw [h X hX])
  rw [he]
  exact card_fixed_torsion_of_involution E.model _ hs hd j

/-- Conjugating the Frobenius lift carries a division point into the
corresponding fibre or its negative. Correct the sign when necessary. -/
private theorem pull_division (E : ShortCurve) (j : ℕ) (f u : GQ)
    (P : Tate.Points E.model)
    (hp : Tate.act E.model u⁻¹ P = P ∨ Tate.act E.model u⁻¹ P = -P)
    (T : Tate.Points E.model) (ht : (2 ^ j : ℕ) • T = P) :
    let a := u⁻¹ * f * u
    ∃ T' : Tate.Points E.model, (2 ^ j : ℕ) • T' = P ∧
      addOrderOf (Tate.act E.model (a * a) T' - T') =
        addOrderOf (Tate.act E.model (f * f) T - T) := by
  intro a
  let e := Tate.act E.model u⁻¹
  have he : (2 ^ j : ℕ) • e T = e P := by rw [← map_nsmul, ht]
  have ha : a * a * u⁻¹ = u⁻¹ * (f * f) := by unfold a; group
  have hv : Tate.act E.model (a * a) (e T) - e T = e (Tate.act E.model (f * f) T - T) := by
    unfold e
    rw [map_sub, ← Tate.act_mul, ha, Tate.act_mul]
  have ho : addOrderOf (Tate.act E.model (a * a) (e T) - e T) =
      addOrderOf (Tate.act E.model (f * f) T - T) := by
    rw [hv]
    exact addOrderOf_injective e.toAddMonoidHom e.injective _
  rcases hp with h | h
  · exact ⟨e T, he.trans h, ho⟩
  · refine ⟨-e T, by rw [← zero_sub, nsmul_sub, nsmul_zero, he.trans h, zero_sub, neg_neg], ?_⟩
    rw [map_neg, neg_sub_neg, ← neg_sub, addOrderOf_neg]
    exact ho

private theorem conjugate_torsion (E : ShortCurve) (j : ℕ) (f u : GQ)
    (h : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model (u⁻¹ * f * u) X = Tate.act E.model cc X) :
    ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model f X = Tate.act E.model (u * cc * u⁻¹) X := by
  intro X hX
  have hh := congrArg (Tate.act E.model u)
    (h (Tate.act E.model u⁻¹ X) (by rw [← map_nsmul, hX, map_zero]))
  rw [← Tate.act_mul, ← Tate.act_mul, ← Tate.act_mul, ← Tate.act_mul,
    show u * (u⁻¹ * f * u) * u⁻¹ = f by group] at hh
  exact hh

/-- Transfer the two estimates with the given constant to a single
Chebotarev class. The action on the torsion is specified up to a
conjugator in the absolute Galois group. -/
theorem simultaneous_class (E : ShortCurve) {D : ℤ} (qK : QuadraticAction D)
    (R : E.model.toAffine.Point) (Y : Tate.Points E.model)
    (hact : ∀ g : GQ, Tate.act E.model g Y = (qK.χ g : ℤ) • Y)
    {C j : ℕ} (g : GQ) (hχ : qK.χ g = -1)
    (ht : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model cc X)
    (hd : ∀ T U : Tate.Points E.model, (2 ^ j : ℕ) • T = Tate.rational E.model R →
      (2 ^ j : ℕ) • U = Y →
      (2 ^ j ∣ C * addOrderOf (Tate.act E.model (g * g) T - T)) ∧
      (2 ^ j ∣ C * addOrderOf (Tate.act E.model (g * g) U - U))) :
    ChebotarevClass fun q => qK.χ (frob q) = -1 ∧
      (∃ u : GQ, ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
        Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X) ∧
      Nat.card {X : Tate.Points E.model // (2 ^ j : ℕ) • X = 0 ∧
        Tate.act E.model (frob q) X = X} ≤ 2 * 2 ^ j ∧
      ∀ T U : Tate.Points E.model, (2 ^ j : ℕ) • T = Tate.rational E.model R →
        (2 ^ j : ℕ) • U = Y →
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) T - T)) ∧
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  have hχ' : ∀ᶠ x in 𝓝 g, qK.χ x = qK.χ g :=
    ((isOpen_discrete ({qK.χ g} : Set ℤˣ)).preimage qK.continuous).mem_nhds (x := g) rfl
  have hs : Tendsto (fun x : GQ => x * x) (𝓝 g) (𝓝 (g * g)) :=
    tendsto_id.mul tendsto_id
  have hr := hs.eventually (match_fibre E j (Tate.rational E.model R) (g * g))
  have hy := hs.eventually (match_fibre E j Y (g * g))
  apply (class_hit g (hχ'.and ((match_fibre E j 0 g).and (hr.and hy)))).mono
  rintro q _ ⟨u,hq,hf,hr',hy'⟩
  rw [map_mul, map_mul, map_inv, mul_comm _ (qK.χ (frob q)), mul_assoc,
    inv_mul_cancel, mul_one, hχ] at hq
  have he := conjugate_torsion E j (frob q) u (fun X hX => (hf X hX).trans (ht X hX))
  refine ⟨hq,⟨u,he⟩,fixed_of_conjugate E j _ u he,?_⟩
  intro T U hT hU
  have hv : Tate.act E.model u⁻¹ Y = Y ∨ Tate.act E.model u⁻¹ Y = -Y := by
    rw [hact]
    rcases Int.units_eq_one_or (qK.χ u⁻¹) with e | e <;> simp [e]
  obtain ⟨T',ht',het⟩ := pull_division E j (frob q) u _
    (Or.inl (Tate.act_rational E.model u⁻¹ R)) T hT
  obtain ⟨U',hu',heu⟩ := pull_division E j (frob q) u Y hv U hU
  rw [← het, ← heu, hr' T' ht', hy' U' hu']
  exact hd T' U' ht' hu'

/-- Uniform simultaneous division bounds at arbitrarily large odd primes.
The loss C is chosen before the level j and the lower bound N for the prime. -/
theorem simultaneous_primes (E : ShortCurve) (D : ℤ) (qK : QuadraticAction D) (hD : D < 0)
    (R : E.model.toAffine.Point) (hR : addOrderOf R = 0)
    (Y : Tate.Points E.model) (hY : addOrderOf Y = 0)
    (hact : ∀ g : GQ, Tate.act E.model g Y = (qK.χ g : ℤ) • Y) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ j N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ q ≠ 2 ∧
      qK.χ (frob q) = -1 ∧
      (∃ u : GQ, ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
        Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X) ∧
      Nat.card {X : Tate.Points E.model // (2 ^ j : ℕ) • X = 0 ∧
        Tate.act E.model (frob q) X = X} ≤ 2 * 2 ^ j ∧
      ∀ T U : Tate.Points E.model, (2 ^ j : ℕ) • T = Tate.rational E.model R →
        (2 ^ j : ℕ) • U = Y →
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) T - T)) ∧
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  obtain ⟨C,hC,h⟩ := simultaneous E D qK hD R hR Y hY hact
  refine ⟨C,hC,fun j N => ?_⟩
  obtain ⟨g,hg,ht,hd⟩ := h j
  have hc := simultaneous_class E qK R Y hact g hg ht hd
  obtain ⟨q,hq,hq',hn⟩ := Kummer.exists_prime_of_proportion
    (hc.proportion.erase (Finset.range (max N 2 + 1)))
  rw [Finset.mem_range] at hn
  exact ⟨q,by omega,hq,by omega,hq'⟩

#print axioms fixed_of_conjugate
#print axioms simultaneous_class
#print axioms simultaneous_primes

end PrimeTwists.Descent
