import SPTBasic
import PrimeTwists.Cyclotomic

/-!
# Continuity and Frobenius determinants on the integral Tate module

Each matrix column modulo ℓ^j is controlled by one algebraic point.
At p ≠ ℓ the determinant of an arithmetic Frobenius is p at every
finite level, hence p in ℤ_[ℓ]. Its distinct positive powers witness
infinitude of the determinant image.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Matrix Filter
open scoped Classical Topology NumberField

variable (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime]

theorem continuous_ρ : Continuous (ρ E ℓ) := by
  apply continuous_matrix
  intro i k
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hc := Tate.act_locallyConstant E.model (tors E ℓ j (Pi.single k 1))
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hc g] with h hh
  rw [tors_equivariant, tors_equivariant, mulVec_single_one, mulVec_single_one] at hh
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hj
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact congrFun (tors_faithful E ℓ j hh) i

/-- Read the Weil multiplier at the finite cyclotomic layer of order ℓ^j. -/
theorem det_level_frob (j p : ℕ) (hp : p.Prime) (hne : p ≠ ℓ) :
    (redMat ℓ j (ρ E ℓ (frob p))).det = p := by
  rw [det_level]
  have h : p.Coprime ℓ := (Nat.coprime_primes hp Fact.out).mpr hne
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Tate.K (ℓ^j)
  let L := IntermediateField.adjoin ℚ {ζ}
  let : IsCyclotomicExtension {ℓ^j} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {ℓ^j} ℚ L
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {ℓ^j} ℚ L
  let F : Level := ⟨L⟩
  let : NumberField F := ⟨⟩
  obtain ⟨P, hP, hL, hfr⟩ := frob_spec p hp F
  have hfinite := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime
    (h.pow_right j) P ((frob p).restrictNormal F)).mp hfr
  let u := Units.map (PadicInt.toZModPow j : ℤ_[ℓ] →+* ZMod (ℓ^j)).toMonoidHom
    (cyclotomicCharacter Tate.K ℓ (frob p).toRingEquiv)
  have hu : IsCyclotomicExtension.Rat.galEquivZMod (ℓ^j) F ((frob p).restrictNormal F) = u :=
    AlgEquiv.galEquivZMod_restrictNormal (frob p) u fun z hz =>
      cyclotomicCharacter.spec ℓ (n := j) (frob p).toRingEquiv z hz
  exact congrArg Units.val (hu.symm.trans hfinite)

theorem det_frob (p : ℕ) (hp : p.Prime) (hne : p ≠ ℓ) :
    (ρ E ℓ (frob p)).det = (p : ℤ_[ℓ]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  rw [map_natCast, RingHom.map_det]
  exact det_level_frob E ℓ j p hp hne

theorem det_level_cc (j : ℕ) : (redMat ℓ j (ρ E ℓ cc)).det = -1 := by
  have hd := congrArg (PadicInt.toZModPow j) (det_cc E ℓ)
  rw [RingHom.map_det, map_neg, map_one] at hd
  exact hd

theorem det_nontorsion : ∃ g : GQ, ∀ m : ℕ, 0 < m → (ρ E ℓ g).det ^ m ≠ 1 := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (ℓ+1)
  refine ⟨frob p, fun m hm => ?_⟩
  rw [det_frob E ℓ p hpr (by omega)]
  have h : 1 < p ^ m := one_lt_pow₀ hpr.one_lt hm.ne'
  exact_mod_cast h.ne'

theorem det_infinite : Set.Infinite (Set.range (fun g => (ρ E ℓ g).det)) := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (ℓ+1)
  have hi : Function.Injective (fun m : ℕ => (p : ℤ_[ℓ])^m) := by
    intro m n he
    apply Nat.pow_right_injective hpr.two_le
    dsimp only at he ⊢
    exact_mod_cast he
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨m, rfl⟩
  refine ⟨frob p ^ m, ?_⟩
  dsimp only
  rw [map_pow, det_pow, det_frob E ℓ p hpr (by omega)]

#print axioms continuous_ρ
#print axioms det_level_frob
#print axioms det_frob
#print axioms det_level_cc
#print axioms det_nontorsion
#print axioms det_infinite

end PrimeTwists.ShaProof
