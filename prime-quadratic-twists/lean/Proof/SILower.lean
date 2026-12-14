import SIImages
import SIIntegral

/-! A polynomial lower bound on a quotient discriminant.

For an odd Galois-stable cyclic kernel, the three image roots compute
the target discriminant after every Galois conjugation. Each individual
abscissa in the period sum comes from a point killed by twice the degree.
Clearing their common denominator therefore gives a nonzero integer. -/

noncomputable section
namespace PrimeTwists.ShaProof
open Elliptic.Specialize Complex
open scoped Classical WeierstrassCurve

private theorem conjugate_sumX (E : ShortCurve) (P : Tate.Points E.model)
    [Fintype (AddSubgroup.zmultiples P)] (g : GQ)
    (hg : ∃ n : ℤ, Tate.act E.model g P = n • P) (Q : Tate.Points E.model) :
    g (sumX (E := E) P Q) = sumX (E := E) P (Tate.act E.model g Q) := by
  let f := Tate.act E.model g
  have hx (R : Tate.Points E.model) : (f R).xCoord = g R.xCoord :=
    WeierstrassCurve.Affine.Point.xCoord_map (W := E.model) g.toAlgHom R
  have hi (i : AddSubgroup.zmultiples P) : f i.val ∈ AddSubgroup.zmultiples P := by
    obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp i.property
    rw [← ha, map_zsmul]
    exact (AddSubgroup.zmultiples P).zsmul_mem
      (AddSubgroup.mem_zmultiples_iff.mpr (hg.imp fun _ h => h.symm)) a
  let e (i : AddSubgroup.zmultiples P) : AddSubgroup.zmultiples P := ⟨_, hi i⟩
  have he : Function.Bijective e := Finite.injective_iff_bijective.mp
    (fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)))
  rw [sumX, sumX, map_sum]
  apply Fintype.sum_equiv (Equiv.ofBijective e he)
  intro i
  rw [map_sub, ← hx, ← hx, map_add]
  rfl

private theorem integral_rootDisc {x : Fin 3 → Tate.K} (h : ∀ i, IsIntegral ℤ (x i)) :
    IsIntegral ℤ (rootDisc x) := by
  have h16 : IsIntegral ℤ (16 : Tate.K) := by simpa using (isIntegral_natCast (R := ℤ) (B := Tate.K) 16)
  exact h16.mul (((((h 0).sub (h 1)).mul ((h 1).sub (h 2))).mul ((h 2).sub (h 0))).pow 2)

private theorem integer_bound {x : Tate.K} (hi : IsIntegral ℤ x)
    (hf : ∀ g : GQ, g x = x) (hn : Tate.embedding x ≠ 0) :
    1 ≤ ‖Tate.embedding x‖ := by
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr hf
  have hr : IsIntegral ℤ r := isIntegral_algebraMap_iff.mp hi
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  rw [show algebraMap ℤ ℚ a = (a:ℚ) by simp, map_intCast, map_intCast] at hn ⊢
  have ha : a ≠ 0 := fun h => hn (by rw [h, Int.cast_zero])
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs ha

private theorem integral_images (E : ShortCurve) (m D : ℕ)
    (hd : ∀ Q : Tate.Points E.model, (2*m) • Q = 0 →
      IsIntegral ℤ ((D : Tate.K) * ((2*m:ℕ) : Tate.K)^2 * Q.xCoord))
    (P : Tate.Points E.model) [Fintype (AddSubgroup.zmultiples P)] (ht : addOrderOf P = m)
    (Q : Tate.Points E.model) (hq : (2:ℕ) • Q = 0) :
    IsIntegral ℤ (((D * (2*m)^2 : ℕ) : Tate.K) * sumX (E := E) P Q) := by
  rw [sumX, Finset.mul_sum, Nat.cast_mul, Nat.cast_pow]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [mul_sub]
  have hk : m • i.val = 0 := by
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp i.property
    rw [← hn, smul_comm, ← ht, addOrderOf_nsmul_eq_zero, smul_zero]
  have hi : (2*m) • i.val = 0 := by rw [mul_smul, hk, nsmul_zero]
  exact (hd _ (by rw [nsmul_add, hi, add_zero, mul_comm, mul_smul, hq, nsmul_zero])).sub (hd _ hi)

/-- The root expression computes the scaled discriminant for any ordering
of three distinct nonzero two-torsion points. -/
private theorem image_disc (E : ShortCurve) (M : PeriodPair)
    (P : Tate.Points E.model) [Fintype (AddSubgroup.zmultiples P)]
    (q : Tate.Points E.model →+ M.ellipticLatticeModel.toAffine.Point)
    (hq : ∀ Q, (2:ℕ) • Q = 0 → q Q = 0 → Q = 0)
    (hx : ∀ Q, (q Q).xCoord = Tate.embedding (sumX (E := E) P Q))
    (d : ℕ) {T : Fin 3 → Tate.Points E.model} (ht : Three T) :
    Tate.embedding (rootDisc (fun i => (d:Tate.K) * sumX (E := E) P (T i))) =
      (d:ℂ)^6 * M.ellipticLatticeModel.Δ := by
  rw [← three_disc (ht.map q hq)]
  simp only [rootDisc, map_mul, map_ofNat, map_pow, map_sub, map_natCast, hx]
  ring

/-- An odd rational cyclic quotient has discriminant bounded below by
a positive constant times the inverse twelfth power of its degree. -/
theorem lower_bound (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L M : PeriodPair) (m : ℕ) (z : ℂ) (P : Tate.Points E.model),
      L.ellipticLatticeModel = E.model⁄ℂ → L.lattice ≤ M.lattice →
      L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = m →
      z ∈ M.lattice → HEq (L.weierstrassPoint z) (embed E P) →
      addOrderOf P = m → Odd m → (∀ g : GQ, ∃ n : ℤ, Tate.act E.model g P = n • P) →
      1 ≤ C * (m:ℝ)^12 * ‖M.ellipticLatticeModel.Δ‖ := by
  obtain ⟨D, hD, hd⟩ := integral_torsion E
  refine ⟨((D:ℝ)*4)^6, by positivity, ?_⟩
  intro L M m z P he h hi hz hp ht ho hs
  have hm : m ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have : Finite (AddSubgroup.zmultiples P) :=
    Nat.finite_of_card_ne_zero ((Nat.card_zmultiples P).trans_ne (ht.trans_ne hm))
  let _ := Fintype.ofFinite (AddSubgroup.zmultiples P)
  obtain ⟨q,hq,hx⟩ := image_points E L M m z P he h hi hz hp ht ho
  obtain ⟨T,hT⟩ := exists_three E
  let d := D*(2*m)^2
  let x := rootDisc (fun i => (d:Tate.K) * sumX (E := E) P (T i))
  have hv : Tate.embedding x = (d:ℂ)^6 * M.ellipticLatticeModel.Δ :=
    image_disc E M P q hq hx d hT
  have hint : IsIntegral ℤ x :=
    integral_rootDisc (fun i => integral_images E m D (hd _ (by positivity)) P ht _ (hT.two i))
  have hfix (g : GQ) : g x = x := by
    have hT' := hT.map (Tate.act E.model g).toAddMonoidHom (fun R _ hR =>
      (Tate.act E.model g).injective (hR.trans (map_zero _).symm))
    apply Tate.embedding.injective
    rw [hv, ← image_disc E M P q hq hx d hT']
    simp only [x, rootDisc, map_mul, map_ofNat, map_pow, map_sub, map_natCast,
      conjugate_sumX E P g (hs g), AddEquiv.coe_toAddMonoidHom]
  have hne : Tate.embedding x ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by unfold d; positivity)))
      M.ellipticLatticeModel.isUnit_Δ.ne_zero
  have hlow := integer_bound hint hfix hne
  rw [hv, norm_mul, norm_pow, Complex.norm_natCast] at hlow
  refine hlow.trans_eq ?_
  unfold d
  push_cast
  ring

#print axioms lower_bound
end PrimeTwists.ShaProof
