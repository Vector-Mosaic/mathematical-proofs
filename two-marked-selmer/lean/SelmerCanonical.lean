import SelmerKummer

/-!
# The two-Selmer group as a subgroup of continuous cohomology

Take the inverse images of the local Kummer images in continuous H¹(ℚ,E[2])
at infinity and at every prime, using the library restriction homomorphisms.
The comparison with the group used in the count sends each cocycle to
its own cohomology class under the identification of the two closures.
-/
noncomputable section
open scoped Classical WeierstrassCurve
open TauCeti TauCeti.ContCohomology WeierstrassCurve
namespace TwoMarked.Selmer
open Descent

abbrev GlobalH1 (x : Label) :=
  H1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2)

variable {x : Label} (hd : (model x).Δ ≠ 0)

/-- The inverse image under restriction of the connecting map's image. -/
def kummerCondition (F : Type) [Field F] [CharZero F] (hd : (model x).Δ ≠ 0) :
    AddSubgroup (GlobalH1 x) :=
  letI := elliptic hd
  (((curve x)⁄F).kummerClassMap 2 (twoUnit F)).range.comap
    ((curve x).torsionRes (placeMap (localBridge F)) 2)

/-- The all-place Kummer-image definition of Sel₂ inside global H¹. -/
def canonicalSelmer (hd : (model x).Δ ≠ 0) : AddSubgroup (GlobalH1 x) :=
  kummerCondition ℝ hd ⊓ ⨅ p : Nat.Primes,
    letI : Fact p.val.Prime := ⟨p.property⟩
    kummerCondition ℚ_[p.val] hd

theorem mem_canonicalSelmer (a : GlobalH1 x) :
    letI := elliptic hd
    a ∈ canonicalSelmer hd ↔
      (curve x).torsionRes (placeMap (localBridge ℝ)) 2 a ∈
        (((curve x)⁄ℝ).kummerClassMap 2 (twoUnit ℝ)).range ∧
      ∀ (p : ℕ) [Fact p.Prime],
        (curve x).torsionRes (placeMap (localBridge ℚ_[p])) 2 a ∈
          (((curve x)⁄ℚ_[p]).kummerClassMap 2 (twoUnit ℚ_[p])).range := by
  let := elliptic hd
  rw [canonicalSelmer,AddSubgroup.mem_inf,AddSubgroup.mem_iInf]
  constructor
  · exact fun h => ⟨h.1,fun p hp => h.2 ⟨p,hp.out⟩⟩
  · intro h
    refine ⟨h.1,fun p => ?_⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact h.2 p.val

theorem globalCocycle_mem_iff {c : Cochain x} (hc : c ∈ cocycles x) :
    H1pi _ _ (globalCocycle hc) ∈ canonicalSelmer hd ↔ c ∈ everywhere x :=
  (mem_canonicalSelmer hd _).trans (everywhere_iff_kummer_images hd hc).symm

namespace KummerComparison

variable (z : Z1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2))

/-- Transport an arbitrary continuous cocycle back to algebraic-closure points. -/
def pullCocycle : Cochain x :=
  fun σ => (globalPoint x).symm (z.val (absoluteGaloisGroupRestrictEquiv ℚ σ)).val

theorem pull_eval (g : AbsoluteGaloisGroup ℚ) :
    globalPoint x (pullCocycle z (toG g)) = (z.val g).val := by
  let e := absoluteGaloisGroupRestrictEquiv ℚ
  change globalPoint x ((globalPoint x).symm (z.val (e (e.symm g))).val) = _
  rw [e.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem pull_mem : pullCocycle z ∈ cocycles x := by
  obtain ⟨hc,hz⟩ := mem_Z1_iff.mp z.property
  have onto : Function.Surjective toG :=
    (absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective
  refine ⟨?_,?_,?_⟩
  · have lc := (IsLocallyConstant.iff_continuous z.val).mpr hc
    exact (lc.comp_continuous (absoluteGaloisGroupRestrictEquiv ℚ).continuous).comp
      (fun T => (globalPoint x).symm T.val)
  · intro σ
    obtain ⟨g,rfl⟩ := onto σ
    apply (globalPoint x).injective
    rw [map_add,pull_eval,map_zero,← two_nsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (z.val g).property
  · intro σ τ
    obtain ⟨g,rfl⟩ := onto σ
    obtain ⟨h,rfl⟩ := onto τ
    apply (globalPoint x).injective
    rw [← map_mul,map_add,globalPoint_act,pull_eval,pull_eval,pull_eval,add_comm]
    exact congrArg Subtype.val (hz g h)

theorem transport_pull : globalCocycle (pull_mem z) = z := by
  apply Subtype.ext
  funext g
  exact Subtype.ext (pull_eval z g)

end KummerComparison
open KummerComparison

/-- No cohomology classes are lost by using algebraic-closure cocycles. -/
theorem global_representative (a : GlobalH1 x) :
    ∃ (c : Cochain x) (hc : c ∈ cocycles x), H1pi _ _ (globalCocycle hc) = a := by
  obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk'_surjective _) a
  exact ⟨pullCocycle z,pull_mem z,congrArg (H1pi _ _) (transport_pull z)⟩

theorem intoH_mem (s : Sel₂ x) : intoH x s ∈ canonicalSelmer hd := by
  obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk'_surjective _) s
  exact (globalCocycle_mem_iff hd (isCocycle z)).mpr z.property

/-- A class in continuous H¹ belongs to the image of the quotient used
in the count exactly when its restriction belongs to every Kummer image. -/
theorem intoH_range : (intoH x).range = canonicalSelmer hd := by
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    exact intoH_mem hd s
  · intro ha
    obtain ⟨c,hc,rfl⟩ := global_representative a
    have he := (globalCocycle_mem_iff hd hc).mp ha
    exact ⟨QuotientAddGroup.mk (⟨c,he⟩ : everywhere x),rfl⟩

/-- Natural additive identification with the all-place Kummer subgroup. -/
def canonicalEquiv (hd : (model x).Δ ≠ 0) : Sel₂ x ≃+ canonicalSelmer hd :=
  AddEquiv.ofBijective ((intoH x).codRestrict _ (intoH_mem hd)) (by
    refine ⟨fun _ _ h => intoH_inj x (congrArg Subtype.val h),fun a => ?_⟩
    have ha : a.val ∈ (intoH x).range := by
      rw [intoH_range hd]
      exact a.property
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,Subtype.ext hs⟩)

theorem canonicalEquiv_apply (s : Sel₂ x) :
    (canonicalEquiv hd s).val = intoH x s := rfl

/-- On representatives the equivalence takes the ordinary cohomology class. -/
theorem canonicalEquiv_mk (z : everywhere x) :
    (canonicalEquiv hd (QuotientAddGroup.mk z)).val =
      H1pi _ _ (globalCocycle (isCocycle z)) := rfl

theorem finite_canonicalSelmer : Finite (canonicalSelmer hd) :=
  letI := finite hd
  Finite.of_equiv _ (canonicalEquiv hd).toEquiv

theorem order_eq_canonical_card : order x = Nat.card (canonicalSelmer hd) :=
  Nat.card_congr (canonicalEquiv hd).toEquiv

end TwoMarked.Selmer

#print axioms TwoMarked.Selmer.mem_canonicalSelmer
#print axioms TwoMarked.Selmer.intoH_range
#print axioms TwoMarked.Selmer.canonicalEquiv
#print axioms TwoMarked.Selmer.canonicalEquiv_mk
#print axioms TwoMarked.Selmer.finite_canonicalSelmer
#print axioms TwoMarked.Selmer.order_eq_canonical_card
