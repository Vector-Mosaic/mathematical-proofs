import SLift
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Finiteness from prime power Selmer probes

Each positive divisor of the order of a Tate–Shafarevich class occurs
as the exact order of a multiple. At that level, a Selmer lift supplies
a probe. A prime cutoff and bounds at the remaining primes therefore
give a single exponent, and its torsion subgroup is finite.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
  IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

attribute [-instance] DivisionRing.toRatAlgebra in
section

/-- Every divisor of a finite additive order is realized inside the same
cyclic subgroup. -/
private theorem order_divisor {G : Type*} [AddCommGroup G] (x : G)
    (hx : 0 < addOrderOf x) {d : ℕ} (hd : 0 < d) (h : d ∣ addOrderOf x) :
    ∃ y : G, addOrderOf y = d := by
  have hn := Nat.div_pos (Nat.le_of_dvd hx h) hd
  refine ⟨(addOrderOf x / d) • x, ?_⟩
  rw [addOrderOf_nsmul_of_dvd hn.ne' (Nat.div_dvd_of_dvd h), Nat.div_div_self h hx.ne']

/-- Finiteness of each nonzero torsion level suffices once the possible
orders of prime power order elements are bounded at every prime, and
elements of prime order are excluded at all sufficiently large primes. -/
private theorem finite_of_orders {G : Type*} [AddCommGroup G]
    (htor : ∀ x : G, 0 < addOrderOf x)
    (hfin : ∀ m : ℕ, 0 < m → Finite (AddSubgroup.torsionBy G (m : ℤ)))
    (hbound : ∀ ℓ : ℕ, ℓ.Prime → ∃ B : ℕ,
      ∀ j : ℕ, ∀ x : G, addOrderOf x = ℓ^j → ℓ^j ≤ B)
    (hlarge : ∃ N : ℕ, ∀ ℓ > N, ℓ.Prime → ∀ x : G, addOrderOf x = ℓ → False) :
    Finite G := by
  obtain ⟨N, hN⟩ := hlarge
  let b (p : ℕ) := if hp : p.Prime then (hbound p hp).choose else 0
  let B := ∑ p ∈ Finset.range (N+1), b p
  have hkill (x : G) : addOrderOf x ∣ B.factorial := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p j hp hd
    by_cases hj : j = 0
    · simp [hj]
    have hpd := (dvd_pow_self p hj).trans hd
    obtain ⟨y, hy⟩ := order_divisor x (htor x) hp.pos hpd
    have hle : p ≤ N := le_of_not_gt (fun hn => hN p hn hp y hy)
    have hmem : p ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    obtain ⟨u, hu⟩ := order_divisor x (htor x) (pow_pos hp.pos j) hd
    have hb : p^j ≤ b p := by
      simp only [b, dite_eq_left hp]
      exact (hbound p hp).choose_spec j u hu
    exact Nat.dvd_factorial (pow_pos hp.pos j)
      (hb.trans (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hmem))
  have := hfin B.factorial (Nat.factorial_pos _)
  let inc : G → AddSubgroup.torsionBy G (B.factorial : ℤ) :=
    fun x => ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hkill x))⟩
  exact Finite.of_injective inc (fun _ _ he => congrArg Subtype.val he)

/-- A Tate–Shafarevich class has finite order, since it lies in the
positive-degree continuous cohomology of a compact group with discrete
coefficients. -/
private theorem sha_order_pos (E : ShortCurve) (x : E.model.sha) : 0 < addOrderOf x := by
  let e := explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup ℚ) E.model.PointCoeff
  rw [← AddSubgroup.addOrderOf_coe x, ← e.addOrderOf_eq]
  exact (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology 0 (e x.val)).addOrderOf_pos

/-- Compare families through their fields and algebras before forming
the separable closures. This avoids expanding the closure construction
when restricting the completion family to the finite places. -/
private theorem sha_same_family {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type}
    {F G : ι → Type} [f : ∀ i, Field (F i)] [g : ∀ i, Field (G i)]
    [a : ∀ i, Algebra K (F i)] [b : ∀ i, Algebra K (G i)]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (F i))
    (u : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (G i))
    (eq : F = G) (ef : HEq f g) (ea : HEq a b) :
    W.shafarevichTateGroup τ = W.shafarevichTateGroup u := by
  cases eq
  cases ef
  cases ea
  exact W.shafarevichTateGroup_eq_shafarevichTateGroup _ _

/-- Forgetting local triviality at infinity maps the all-place group
into the one used by the probes. -/
private theorem sha_le_finite_places {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    (u : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    W.sha ≤ W.shafarevichTateGroup u := by
  refine (W.sha_eq_shafarevichTateGroup τ).le.trans
    ((W.shafarevichTateGroup_le_comp τ Sum.inl).trans ?_)
  apply le_of_eq
  exact sha_same_family W (fun v => τ (.inl v)) u rfl HEq.rfl HEq.rfl

private theorem selmer_preimage (E : ShortCurve) (m : ℕ) (hm : 0 < m)
    (x : E.model.sha) (hx : addOrderOf x = m) :
    ∃ c : E.model.selmerGroup placesQ m,
      addOrderOf (E.model.selmerShaMap placesQ m c).val.val = m := by
  let y : E.model.shafarevichTateGroup placesQ :=
    ⟨x.val, sha_le_finite_places E.model (fun _ => IsSepClosed.lift) placesQ x.property⟩
  have hy : addOrderOf y = m := (AddSubgroup.addOrderOf_coe y).symm.trans
    ((AddSubgroup.addOrderOf_coe x).trans hx)
  let u : AddSubgroup.torsionBy (E.model.shafarevichTateGroup placesQ) (m : ℤ) :=
    ⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← hy, addOrderOf_nsmul_eq_zero])⟩
  have hm' : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  obtain ⟨c, hc⟩ := E.model.selmerShaMap_surjective placesQ hm' u
  refine ⟨c, ?_⟩
  rw [hc]
  exact (AddSubgroup.addOrderOf_coe x).trans hx

/-- A class of exact positive order m gives a probe of the same
level, with full order measured in cohomology of all geometric points. -/
theorem probe_of_sha (E : ShortCurve) (m : ℕ) (hm : 0 < m)
    (x : E.model.sha) (hx : addOrderOf x = m) :
    ∃ z : GQ → Tate.Points E.model, Sel E m z ∧ FullOrder E m z := by
  obtain ⟨c, hc⟩ := selmer_preimage E m hm x hx
  exact selmer_probe E m hm c hc

/-- Prime-by-prime bounds on the levels of full order probes, together
with the absence of prime-level probes for large primes, imply
finiteness of the all-place Tate–Shafarevich group. -/
theorem finite_of_probes (E : ShortCurve)
    (hbound : ∀ ℓ : ℕ, ℓ.Prime → ∃ B : ℕ,
      ∀ j : ℕ, ∀ z, Sel E (ℓ^j) z → FullOrder E (ℓ^j) z → ℓ^j ≤ B)
    (hlarge : ∃ N : ℕ, ∀ ℓ > N, ℓ.Prime →
      ∀ z, Sel E ℓ z → FullOrder E ℓ z → False) : Finite E.model.sha := by
  refine finite_of_orders (sha_order_pos E) ?_ ?_ ?_
  · intro m hm
    let : NeZero m := ⟨hm.ne'⟩
    exact E.model.finite_torsionBy_sha m
  · intro ℓ hℓ
    obtain ⟨B,hB⟩ := hbound ℓ hℓ
    refine ⟨B, ?_⟩
    intro j x hx
    obtain ⟨z, hz, ho⟩ := probe_of_sha E _ (pow_pos hℓ.pos j) x hx
    exact hB j z hz ho
  · obtain ⟨N,hN⟩ := hlarge
    refine ⟨N, ?_⟩
    intro ℓ hl hℓ x hx
    obtain ⟨z, hz, ho⟩ := probe_of_sha E _ hℓ.pos x hx
    exact hN ℓ hl hℓ z hz ho

#print axioms probe_of_sha
#print axioms finite_of_probes

end
end PrimeTwists.ShaProof
