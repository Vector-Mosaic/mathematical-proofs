import SIRoots
import ECPeriodInclusion

/-! The three nonzero points killed by two stay distinct under an odd quotient.
Their images have algebraic abscissas given by the finite period sums. -/

noncomputable section
namespace PrimeTwists.ShaProof
open Elliptic.Specialize Complex TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

/-- The quotient abscissa over the algebraic closure, before choosing complex lifts. -/
def sumX {E : ShortCurve} (P : Tate.Points E.model) [Fintype (AddSubgroup.zmultiples P)]
    (Q : Tate.Points E.model) : Tate.K :=
  ∑ i : AddSubgroup.zmultiples P, ((Q + i.val).xCoord - i.val.xCoord)

private theorem identify (E : ShortCurve) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (h : W = E.model⁄ℂ) :
    ∃ f : Tate.Points E.model →+ W.toAffine.Point, Function.Injective f ∧
      (∀ Q, (f Q).xCoord = Tate.embedding Q.xCoord) ∧
      ∀ Q R, HEq R (embed E Q) → f Q = R := by
  subst W
  refine ⟨embed E, embed_injective E, ?_, fun Q R h => (eq_of_heq h).symm⟩
  intro Q
  exact Point.xCoord_map (W := E.model) (IsAlgClosed.lift (R := ℚ) (S := Tate.K) (M := ℂ)) Q

private def kernelPt {L M : PeriodPair} (i : periodKernel L M) :
    L.ellipticLatticeModel.toAffine.Point := i.val

private theorem period_quotient (L M : PeriodPair) (h : L.lattice ≤ M.lattice)
    [Fintype (periodKernel L M)] :
    ∃ q : L.ellipticLatticeModel.toAffine.Point →+ M.ellipticLatticeModel.toAffine.Point,
      (∀ Q, q Q = 0 ↔ Q ∈ periodKernel L M) ∧
      ∀ Q, (q Q).xCoord =
        ∑ i : periodKernel L M, ((Q + (kernelPt i)).xCoord -
          (kernelPt i).xCoord) := by
  have hn := (period_card L M h).symm.trans_ne Nat.card_pos.ne'
  obtain ⟨e,_,he,_⟩ := period_inclusion L M h hn
  simp only [Hom.pointMap_ofIsogeny_eq_toPointHom] at he
  refine ⟨e.toPointHom, ?_, ?_⟩
  · intro Q
    obtain ⟨z,rfl⟩ := L.weierstrassPoint_surjective Q
    rw [he, M.weierstrassPoint_eq_zero_iff, period_mem L M h]
  intro Q
  obtain ⟨z,rfl⟩ := L.weierstrassPoint_surjective Q
  obtain ⟨a,u,ha,hu⟩ := period_reps L M h
  rw [he]
  simpa only [L.weierstrassPoint_add, ha, kernelPt] using (period_sum_all L M a u hu z).1

private theorem kernel_equiv (E : ShortCurve) (L M : PeriodPair) (m : ℕ)
    (P : Tate.Points E.model) (ht : addOrderOf P = m) (hodd : Odd m)
    (f : Tate.Points E.model →+ L.ellipticLatticeModel.toAffine.Point)
    (hf : Function.Injective f) (hp : f P ∈ periodKernel L M)
    (hc : Nat.card (periodKernel L M) = m) :
    ∃ e : AddSubgroup.zmultiples P ≃ periodKernel L M, ∀ i, (e i).val = f i.val := by
  have h₀ : m ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
  have : Finite (periodKernel L M) := Nat.finite_of_card_ne_zero (hc.trans_ne h₀)
  have hi (i : AddSubgroup.zmultiples P) : f i.val ∈ periodKernel L M := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp i.property
    rw [← hk, map_zsmul]
    exact (periodKernel L M).zsmul_mem hp k
  let e (i : AddSubgroup.zmultiples P) : periodKernel L M := ⟨_, hi i⟩
  have he : Function.Bijective e := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · exact fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
    rw [Nat.card_zmultiples, ht, hc]
  exact ⟨Equiv.ofBijective e he, fun _ => rfl⟩

theorem image_points (E : ShortCurve) (L M : PeriodPair) (m : ℕ) (z : ℂ)
    (P : Tate.Points E.model) [Fintype (AddSubgroup.zmultiples P)]
    (he : L.ellipticLatticeModel = E.model⁄ℂ) (h : L.lattice ≤ M.lattice)
    (hi : L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = m)
    (hz : z ∈ M.lattice) (hp : HEq (L.weierstrassPoint z) (embed E P))
    (ht : addOrderOf P = m) (ho : Odd m) :
    ∃ q : Tate.Points E.model →+ M.ellipticLatticeModel.toAffine.Point,
      (∀ Q, (2:ℕ) • Q = 0 → q Q = 0 → Q = 0) ∧
      ∀ Q, (q Q).xCoord = Tate.embedding (sumX (E := E) P Q) := by
  have h₀ : m ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have hc := (period_card L M h).trans hi
  have : Finite (periodKernel L M) := Nat.finite_of_card_ne_zero (hc.trans_ne h₀)
  let _ := Fintype.ofFinite (periodKernel L M)
  obtain ⟨f,hf,hx,hp'⟩ := identify E L.ellipticLatticeModel he
  have hker : f P ∈ periodKernel L M := by
    rw [hp' P _ hp, period_mem L M h]
    exact hz
  obtain ⟨e,hee⟩ := kernel_equiv E L M m P ht ho f hf hker hc
  obtain ⟨q,hq,hx'⟩ := period_quotient L M h
  refine ⟨q.comp f, ?_, fun Q => ?_⟩
  · intro Q hQ hk
    let R : periodKernel L M := ⟨f Q,(hq _).mp hk⟩
    have hm : m • R = 0 := hc ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_natCard R)
    have ht' : (2:ℕ) • R = 0 := Subtype.ext (by
      change (2:ℕ) • f Q = 0
      rw [← map_nsmul, hQ, map_zero])
    have hd : addOrderOf R ∣ Nat.gcd 2 m := Nat.dvd_gcd
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht') (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    rw [(Nat.coprime_two_left.mpr ho).gcd_eq_one] at hd
    have hr : R = 0 := by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    exact hf ((congrArg Subtype.val hr).trans (map_zero f).symm)
  rw [AddMonoidHom.comp_apply, hx', sumX, map_sum]
  symm
  apply Fintype.sum_equiv e
  intro i
  have hi : kernelPt (e i) = f i.val := hee i
  rw [map_sub, hi, ← map_add, hx, hx]

#print axioms image_points
end PrimeTwists.ShaProof
