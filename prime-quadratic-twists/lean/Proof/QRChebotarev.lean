import KDPrime

/-!
# A second prime with prescribed translation orders

Take a single open normal subgroup fixing both division points and the
entire finite torsion group. Normality controls the square of Frobenius
in the same quotient, even after the conjugator is chosen. For a rational
centre, changing the division point contributes a torsion difference
fixed by the square. For the second centre we retain the given invariance
under conjugating the square.
-/

noncomputable section
namespace PrimeTwists.Descent
open Filter
open scoped Classical Topology WeierstrassCurve

private theorem division_neighbourhood (E : ShortCurve) (j : ℕ) (H : Subgroup GQ)
    (hH : IsOpen (H : Set GQ)) (T U : Tate.Points E.model) :
    ∃ N : Subgroup GQ, N.Normal ∧ IsOpen (N : Set GQ) ∧ N ≤ H ∧
      ∀ x ∈ N, Tate.act E.model x T = T ∧ Tate.act E.model x U = U ∧
        ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 → Tate.act E.model x X = X := by
  have hf (P : Tate.Points E.model) : ∀ᶠ x in 𝓝 (1 : GQ), Tate.act E.model x P = P :=
    ((IsLocallyConstant.iff_eventually_eq _).mp (Tate.act_locallyConstant E.model P) 1).mono
      fun _ h => h.trans (WeierstrassCurve.Affine.Point.map_id P)
  have ht : ∀ᶠ x in 𝓝 (1 : GQ), ∀ v : Kummer.V j,
      Tate.act E.model x (Tate.tors E.model j v) = Tate.tors E.model j v :=
    eventually_all.mpr fun v => hf _
  have hh : ∀ᶠ x in 𝓝 (1 : GQ), x ∈ H := hH.mem_nhds H.one_mem
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (hh.and ((hf T).and ((hf U).and ht)))
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hv
  refine ⟨N.toSubgroup, N.isNormal', N.isOpen', fun _ hx => (hV (hN hx)).1, ?_⟩
  intro x hx
  obtain ⟨hT,hU,ht'⟩ := (hV (hN hx)).2
  refine ⟨hT, hU, ?_⟩
  intro X hX
  obtain ⟨v, rfl⟩ := (Tate.tors_kernel E.model j X).mp hX
  exact ht' v

private theorem act_congr_mod (E : ShortCurve) (N : Subgroup GQ) (P : Tate.Points E.model)
    (hP : ∀ x ∈ N, Tate.act E.model x P = P) {x y : GQ} (h : x⁻¹ * y ∈ N) :
    Tate.act E.model y P = Tate.act E.model x P := by
  have he := Tate.act_mul E.model x (x⁻¹ * y) P
  rwa [mul_inv_cancel_left, hP _ h] at he

/-- On the division fibre of a rational point, conjugating the square
preserves the order of the displacement of any single chosen lift. -/
private theorem rational_conjugate_order (E : ShortCurve) (j : ℕ)
    (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (2 ^ j : ℕ) • T = Tate.rational E.model R) (g u : GQ)
    (ht : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model cc X) :
    addOrderOf (Tate.act E.model (u * (g * g) * u⁻¹) T - T) =
      addOrderOf (Tate.act E.model (g * g) T - T) := by
  have hf (X : Tate.Points E.model) (hX : (2 ^ j : ℕ) • X = 0) :
      Tate.act E.model (g * g) X = X := by
    have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
    rw [Tate.act_mul, ht _ (by rw [← map_nsmul, hX, map_zero]), ht X hX, ← Tate.act_mul, hc]
    exact WeierstrassCurve.Affine.Point.map_id X
  have h := hf (Tate.act E.model u⁻¹ T - T)
    (by rw [nsmul_sub, ← map_nsmul, hT, Tate.act_rational, sub_self])
  rw [map_sub] at h
  have hd : Tate.act E.model (g * g) (Tate.act E.model u⁻¹ T) - Tate.act E.model u⁻¹ T =
      Tate.act E.model (g * g) T - T := by
    rw [sub_eq_iff_eq_add.mp h]
    abel
  have he : Tate.act E.model (u * (g * g) * u⁻¹) T - T =
      Tate.act E.model u (Tate.act E.model (g * g) T - T) := by
    rw [← hd, map_sub, ← Tate.act_mul, ← Tate.act_mul, ← Tate.act_mul, mul_inv_cancel]
    exact congrArg (fun X => Tate.act E.model (u * (g * g) * u⁻¹) T - X)
      (WeierstrassCurve.Affine.Point.map_id T).symm
  rw [he]
  exact addOrderOf_injective (Tate.act E.model u).toAddMonoidHom (Tate.act E.model u).injective _

/-- The second-prime selection lets the two translations have different
losses C and D. One conjugator controls both the coset and the involution. -/
theorem second_primes (E : ShortCurve) (j : ℕ) (H : Subgroup GQ) [H.Normal]
    (hH : IsOpen (H : Set GQ)) (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (2 ^ j : ℕ) • T = Tate.rational E.model R)
    (A U : Tate.Points E.model) (hU : (2 ^ j : ℕ) • U = A) (g : GQ)
    (hg : cc⁻¹ * g ∈ H)
    (ht : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model cc X)
    (ha : ∀ u : GQ, Tate.act E.model (u * (g * g) * u⁻¹) A = A ∧
      addOrderOf (Tate.act E.model (u * (g * g) * u⁻¹) U - U) =
        addOrderOf (Tate.act E.model (g * g) U - U))
    {C D : ℕ}
    (hr : 2 ^ j ∣ C * addOrderOf (Tate.act E.model (g * g) T - T))
    (hu : 2 ^ j ∣ D * addOrderOf (Tate.act E.model (g * g) U - U)) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q ≠ 2 ∧
      (∃ u : GQ, (u * cc * u⁻¹)⁻¹ * frob q ∈ H ∧
        ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
          Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X) ∧
      Nat.card {X : Tate.Points E.model // (2 ^ j : ℕ) • X = 0 ∧
        Tate.act E.model (frob q) X = X} ≤ 2 * 2 ^ j ∧
      Tate.act E.model (frob q * frob q) A = A ∧
      (2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) T - T)) ∧
      (2 ^ j ∣ D * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) := by
  obtain ⟨J, hJ, hj, hle, hf⟩ := division_neighbourhood E j H hH T U
  have hc : ChebotarevClass fun q => ∃ u : GQ, (u * g * u⁻¹)⁻¹ * frob q ∈ J := by
    obtain ⟨F, g', h⟩ := exists_frobenius_class J hJ hj g
    exact ⟨F, g', ∅, fun q _ hq _ => h q hq⟩
  obtain ⟨q, hq, ⟨u, hx⟩, hn⟩ := Kummer.exists_prime_of_proportion
    (hc.proportion.erase (Finset.range (max N 2 + 1)))
  rw [Finset.mem_range] at hn
  have hcoset : (u * cc * u⁻¹)⁻¹ * frob q ∈ H := by
    have h := H.mul_mem ((inferInstance : H.Normal).conj_mem _ hg u) (hle hx)
    convert h using 1
    group
  have hsq : (u * (g * g) * u⁻¹)⁻¹ * (frob q * frob q) ∈ J := by
    have h := J.mul_mem (hJ.conj_mem' _ hx (u * g * u⁻¹)) hx
    convert h using 1
    group
  have he (X : Tate.Points E.model) (hX : (2 ^ j : ℕ) • X = 0) :
      Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X := by
    refine (act_congr_mod E J X (fun x h => (hf x h).2.2 X hX) hx).trans ?_
    rw [Tate.act_mul, Tate.act_mul, ht _ (by rw [← map_nsmul, hX, map_zero]),
      ← Tate.act_mul, ← Tate.act_mul]
  have hT' := act_congr_mod E J T (fun x h => (hf x h).1) hsq
  have hU' := act_congr_mod E J U (fun x h => (hf x h).2.1) hsq
  refine ⟨q, by omega, hq, by omega, ⟨u, hcoset, he⟩,
    fixed_of_conjugate E j _ u he, ?_, ?_, ?_⟩
  · have h := congrArg (fun X => (2 ^ j : ℕ) • X) hU'
    simp only [← map_nsmul, hU, (ha u).1] at h
    exact h
  · rwa [hT', rational_conjugate_order E j R T hT g u ht]
  · rwa [hU', (ha u).2]

#print axioms second_primes

end PrimeTwists.Descent
