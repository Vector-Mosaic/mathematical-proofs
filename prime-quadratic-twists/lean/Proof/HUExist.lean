import HUExistCore

/-!
# A complex realization with a prescribed value

Finite prefixes of subsets of the natural numbers give continuum many
distinct germs. Transcendence bases on the two sides therefore have equal
cardinality. Match the distinguished members of the bases before extending
the resulting polynomial isomorphism to the algebraic closures.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Filter Cardinal
open scoped Classical Cardinal

namespace Ultra
attribute [local instance] char_zero closed

private def initial (S : Set ℕ) (i : ℕ) := (Finset.range i).filter (· ∈ S)

private theorem cardinal (x : ℕ → Tate.K) (hx : Function.Injective x) : #K = 𝔠 := by
  apply le_antisymm
  · have hi : Function.Injective (fun f : ℕ → Tate.K => Tate.embedding ∘ f) :=
      fun f g h => funext fun n => Tate.embedding.injective (congrFun h n)
    exact (mk_le_of_surjective quotient_onto).trans <| (mk_le_of_injective hi).trans_eq (by
      rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0])
  · let f := fun S : Set ℕ => quotient fun i => x (Encodable.encode (initial S i))
    have hf : Function.Injective f := by
      intro S T h
      have he := (quotient_eq _ _).mp h
      ext n
      have hn : ∀ᶠ i in Ω, n < i :=
        (eventually_gt_atTop n).filter_mono (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
      obtain ⟨i,hi,hn'⟩ := (he.and hn).exists
      have heq : initial S i = initial T i := Encodable.encode_injective (hx hi)
      simpa [initial, hn'] using (show n ∈ initial S i ↔ n ∈ initial T i by rw [heq])
    simpa only [mk_set, mk_nat, two_power_aleph0] using mk_le_of_injective hf

private theorem extend {K L ι κ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [CharZero L] [IsAlgClosed L] {v : ι → K} {w : κ → L}
    (e : ι ≃ κ) (hA : IsTranscendenceBasis ℚ v) (hB : IsTranscendenceBasis ℚ w) :
    ∃ f : K ≃+* L, ∀ i, f (v i) = w (e i) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hA
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hB
  let φ := hA.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv ℚ e).trans hB.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L φ.toRingEquiv, ?_⟩
  intro i
  have hv := IsAlgClosure.equivOfEquiv_algebraMap K L φ.toRingEquiv
    (hA.1.aevalEquiv (MvPolynomial.X i))
  simpa [φ] using hv

private theorem match_value {K L : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [CharZero L] [IsAlgClosed L]
    {x : K} {t : L} (hx : Transcendental ℚ x)
    (ht : Transcendental ℚ t) (hk : #K = 𝔠) (hl : #L = 𝔠) : ∃ e : K ≃+* L, e x = t := by
  obtain ⟨A,hxA,hA⟩ := exists_isTranscendenceBasis_superset (s := {x})
    ((algebraicIndependent_singleton_iff ⟨x, Set.mem_singleton x⟩).mpr hx)
  obtain ⟨B,htB,hB⟩ := exists_isTranscendenceBasis_superset (s := {t})
    ((algebraicIndependent_singleton_iff ⟨t, Set.mem_singleton t⟩).mpr ht)
  have ha := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hA
    mk_le_aleph0 (by rw [hk]; exact aleph0_lt_continuum)
  have hb := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hB
    mk_le_aleph0 (by rw [hl]; exact aleph0_lt_continuum)
  obtain ⟨d⟩ := Cardinal.eq.mp (ha.symm.trans (hk.trans (hl.symm.trans hb)))
  let i : A := ⟨x,hxA (Set.mem_singleton x)⟩
  let j : B := ⟨t,htB (Set.mem_singleton t)⟩
  let e := d.trans (Equiv.swap (d i) j)
  have he : e i = j := by
    unfold e
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨f,hf⟩ := extend e hA hB
  refine ⟨f, ?_⟩
  exact (hf i).trans (congrArg Subtype.val he)

end Ultra

attribute [local instance] Ultra.char_zero Ultra.closed

/-- An injective sequence of algebraic numbers can be sent to any prescribed
transcendental complex number by a surjective ultrafilter evaluation. -/
theorem ultra_eval (x : ℕ → Tate.K) (hx : Function.Injective x)
    (t : ℂ) (ht : Transcendental ℚ t) : ∃ L : Eval, L.e x = t := by
  obtain ⟨e, he⟩ := Ultra.match_value (Ultra.transcendental x hx) ht (Ultra.cardinal x hx) mk_complex
  refine ⟨⟨e.toRingHom.comp Ultra.quotient, e.surjective.comp Ultra.quotient_onto, ?_⟩, he⟩
  intro a
  change e (Ultra.quotient a) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ultra.quotient_zero]

#print axioms ultra_eval
end PrimeTwists.Hecke
