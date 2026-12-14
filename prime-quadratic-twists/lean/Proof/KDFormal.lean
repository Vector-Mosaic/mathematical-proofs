import Mathlib
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.Different.Trace
import TauCeti.Topology.Algebra.ValuativeRel.Completion
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Trace-one descent through the formal group

The usual trace-one contraction solves the cocycle problem on each
successive quotient. Compactness of the integer ring supplies a point
solving all the congruences simultaneously.
-/

noncomputable section

namespace PrimeTwists.Descent
open WeierstrassCurve IsLocalRing
open scoped Topology

section Trace

variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]

/-- The negative trace-weighted sum is an additive primitive modulo J.
Only the cocycle relation needs to hold modulo J. -/
private theorem trace_step (a : R) (ha : ∑ g : G, g • a = 1) (J : Ideal R)
    (v : G → R) (hv : ∀ g h, v (g * h) - (v g + g • v h) ∈ J) (g : G) :
    let u := -(∑ h : G, (h • a) * v h)
    Ideal.Quotient.mk J (g • u) = Ideal.Quotient.mk J (v g) + Ideal.Quotient.mk J u := by
  let π := Ideal.Quotient.mk J
  have he : ∀ h, π (g • v h) = π (v (g * h)) - π (v g) := by
    intro h
    have hx : π (v (g * h)) = π (v g + g • v h) := Ideal.Quotient.eq.mpr (hv g h)
    rw [hx, map_add, add_sub_cancel_left]
  have hw : ∑ h : G, π ((g * h) • a) = 1 := by
    rw [show (∑ h : G, π ((g * h) • a)) = ∑ h : G, π (h • a) from
      Equiv.sum_comp (Equiv.mulLeft g) (fun h ↦ π (h • a)), ← map_sum, ha, map_one]
  have hh : ∑ h : G, π ((g * h) • a) * π (v (g * h)) = ∑ h : G, π (h • a) * π (v h) :=
    Equiv.sum_comp (Equiv.mulLeft g) (fun h ↦ π (h • a) * π (v h))
  dsimp only
  change π _ = π _ + π _
  simp only [smul_neg, Finset.smul_sum, smul_mul', ← mul_smul, map_neg, map_sum, map_mul, he,
    mul_sub, Finset.sum_sub_distrib, hh, ← Finset.sum_mul, hw, one_mul]
  abel

end Trace


section Compactness

variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] [CompactSpace R]

private theorem solve_ideal_system {ι : Type*} {I : Ideal R} (hI : IsAdic I)
    (f : ι → I → R) (hf : ∀ i, Continuous (f i))
    (h : ∀ k : ℕ, ∃ t : I, ∀ i, f i t ∈ I ^ (k + 1)) :
    ∃ t : I, ∀ i, f i t = 0 := by
  have hIc : IsClosed (I : Set R) := by simpa using hI.isClosed_pow 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp hIc.isCompact
  let B (k : ℕ) : Set I := ⋂ i, (f i) ⁻¹' ↑(I ^ (k + 1) : Ideal R)
  have hBc (k : ℕ) : IsClosed (B k) :=
    isClosed_iInter fun i ↦ (hI.isClosed_pow _).preimage (hf i)
  have hBd : Antitone B := by
    intro k l hkl t ht
    exact Set.mem_iInter.mpr fun i ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hkl)
      (Set.mem_iInter.mp ht i)
  have hB (k : ℕ) : (B k).Nonempty := by
    obtain ⟨t, ht⟩ := h k
    exact ⟨t, Set.mem_iInter.mpr ht⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B
    hBd.directed_ge hB (fun k ↦ (hBc k).isCompact) hBc
  refine ⟨t, fun i ↦ ?_⟩
  by_contra hne
  have hd : {f i t}ᶜ ∈ 𝓝 (0 : R) := isClosed_singleton.isOpen_compl.mem_nhds (fun he ↦ hne (Eq.symm he))
  obtain ⟨k, _, hk⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hd
  have hm : f i t ∈ I ^ (k+1) := Set.mem_iInter.mp (Set.mem_iInter.mp ht k) i
  exact (hk (Ideal.pow_le_pow_right (Nat.le_succ k) hm)) rfl

end Compactness

private theorem smul_mem_pow {R G : Type*} [CommRing R] [IsLocalRing R] [Group G]
    [MulSemiringAction G R] (g : G) {x : R} {n : ℕ} (hx : x ∈ maximalIdeal R ^ n) :
    g • x ∈ maximalIdeal R ^ n := by
  let σ := MulSemiringAction.toRingAut G R g
  have : IsLocalHom σ.toRingHom := ⟨fun x h ↦ (isUnit_map_iff σ x).mp h⟩
  have h := Ideal.mem_map_of_mem σ.toRingHom hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le σ.toRingHom) _ h


section Formal

open FormalGroupPoint

variable {R G : Type*} [CommRing R] [IsLocalRing R] [UniformSpace R]
  [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsTopologicalRing R]
  [IsLinearTopology R R] [Fact (IsAdic (maximalIdeal R))] {C : WeierstrassCurve R}
  [Group G] [Fintype G] [MulSemiringAction G R]

local notation "𝔪" => maximalIdeal R
local notation "D" => FormalGroupPoint C 𝔪

private theorem graded_parameter {k : ℕ} (hk : 0 < k) {P Q : D}
    (hP : P.val ∈ 𝔪 ^ k) (hQ : Q.val ∈ 𝔪 ^ k) :
    (P + Q).val - (P.val + Q.val) ∈ 𝔪 ^ (k + 1) :=
  Ideal.pow_le_pow_right (show k + 1 ≤ 2 * k by omega)
    (C.formalAddEval_sub_add_mem (Fact.out : IsAdic 𝔪) hP hQ)

/-- A cocycle at depth k is a coboundary up to depth k+1. -/
private theorem correct_formal (A : G → D →+ D) (hA : ∀ (g : G) (P : D), (A g P).val = g • P.val)
  (a : R) (ha : ∑ g : G, g • a = 1)
    {k : ℕ} (hk : 0 < k) (x : G → D)
    (hx : ∀ g h, x (g * h) = x g + A g (x h)) (hd : ∀ g, (x g).val ∈ 𝔪 ^ k) :
    ∃ u : D, ∀ g, (x g + u - A g u).val ∈ 𝔪 ^ (k + 1) := by
  let t := -(∑ h : G, (h • a) * (x h).val)
  have ht : t ∈ 𝔪 ^ k := neg_mem (Ideal.sum_mem _ fun h _ ↦ Ideal.mul_mem_left _ _ (hd h))
  let u : D := ⟨t, Ideal.pow_le_self hk.ne' ht⟩
  have hc (g h : G) : (x (g * h)).val - ((x g).val + g • (x h).val) ∈ 𝔪 ^ (k+1) := by
    rw [hx, ← hA]
    exact graded_parameter hk (hd g) (by rw [hA]; exact smul_mem_pow _ (hd h))
  refine ⟨u, fun g ↦ ?_⟩
  let π := Ideal.Quotient.mk (𝔪 ^ (k+1))
  have hgu : (A g u).val ∈ 𝔪 ^ k := by rw [hA]; exact smul_mem_pow _ ht
  have hres : (x g + u - A g u).val ∈ 𝔪 ^ k :=
    (filtration C 𝔪 k).sub_mem ((filtration C 𝔪 k).add_mem (hd g) ht) hgu
  have he : π (A g u).val = π (x g).val + π u.val := by
    rw [hA]
    exact trace_step a ha _ (fun h ↦ (x h).val) hc g
  have hr : π (x g + u - A g u + A g u).val = π ((x g + u - A g u).val + (A g u).val) :=
    Ideal.Quotient.eq.mpr (graded_parameter hk hres hgu)
  have hxg : π (x g + u).val = π ((x g).val + u.val) :=
    Ideal.Quotient.eq.mpr (graded_parameter hk (hd g) ht)
  rw [sub_add_cancel, hxg, map_add, map_add, he] at hr
  exact Ideal.Quotient.eq_zero_iff_mem.mp (add_right_cancel (hr.symm.trans (zero_add _).symm))

private theorem approximate_formal (A : G → D →+ D) (hA : ∀ (g : G) (P : D), (A g P).val = g • P.val)
  (a : R) (ha : ∑ g : G, g • a = 1)
    (x : G → D) (hx : ∀ g h, x (g * h) = x g + A g (x h)) :
    ∀ k : ℕ, ∃ y : D, ∀ g, (x g + y - A g y).val ∈ 𝔪 ^ (k+1) := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, fun g ↦ by simpa using (x g).property⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    let r (g : G) := x g + y - A g y
    have hr (g h : G) : r (g*h) = r g + A g (r h) := by
      have mulA : A (g*h) y = A g (A h y) :=
        FormalGroupPoint.ext (by simp only [hA, mul_smul])
      dsimp only [r]
      rw [hx, map_sub, map_add, mulA]
      abel
    obtain ⟨u, hu⟩ := correct_formal A hA a ha (Nat.succ_pos k) r hr hy
    refine ⟨y + u, fun g ↦ ?_⟩
    rw [show x g + (y + u) - A g (y + u) = r g + u - A g u by
      dsimp only [r]; rw [map_add]; abel]
    exact hu g


private theorem continuous_parameter_add {X : Type*} [TopologicalSpace X]
    (f h : X → D) (hf : Continuous fun t ↦ (f t).val)
    (hh : Continuous fun t ↦ (h t).val) :
    Continuous fun t ↦ (f t + h t).val := by
  let u (t : X) := Sum.elim (fun _ : Unit ↦ (f t).val) (fun _ : Unit ↦ (h t).val)
  exact MvPowerSeries.continuous_eval₂_of_continuous (φ := RingHom.id R)
    continuous_id (a := u) (by rintro (_ | _); exact hf; exact hh)
    (fun t ↦ MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent (by
      rintro (_ | _)
      · exact (f t).hasEval
      · exact (h t).hasEval)) C.formalAdd

private theorem continuous_parameter_neg {X : Type*} [TopologicalSpace X]
    (f : X → D) (hf : Continuous fun t ↦ (f t).val) :
    Continuous fun t ↦ (-f t).val :=
  PowerSeries.continuous_eval₂_of_continuous (φ := RingHom.id R) continuous_id
    hf (fun t ↦ (f t).hasEval) C.formalInverse

/-- Trace-one descent in the formal group. Its addition is linear modulo
the next filtration step, and each set of approximate solutions is closed. -/
theorem formal_parameter_hilbert90 [CompactSpace R]
    (A : G → D →+ D) (hA : ∀ (g : G) (P : D), (A g P).val = g • P.val)
  (a : R) (ha : ∑ g : G, g • a = 1)
    (hs : ∀ g : G, Continuous fun z : R ↦ g • z)
    (x : G → D) (hx : ∀ g h, x (g * h) = x g + A g (x h)) :
    ∃ y : D, ∀ g, x g = A g y - y := by
  let P (t : 𝔪) : D := ⟨t, t.property⟩
  let f (g : G) (t : 𝔪) := (x g + P t - A g (P t)).val
  have hf (g : G) : Continuous (f g) := by
    have hg : Continuous (fun t ↦ (A g (P t)).val) := by
      simp only [hA]
      exact (hs g).comp continuous_subtype_val
    simp only [f, sub_eq_add_neg]
    exact continuous_parameter_add (fun t ↦ x g + P t) (fun t ↦ -(A g (P t)))
      (continuous_parameter_add _ _ continuous_const continuous_subtype_val)
      (continuous_parameter_neg _ hg)
  obtain ⟨t, ht⟩ := solve_ideal_system (Fact.out : IsAdic 𝔪) f hf (by
    intro k
    obtain ⟨u, hu⟩ := approximate_formal A hA a ha x hx k
    exact ⟨⟨u.val, u.property⟩, hu⟩)
  refine ⟨P t, fun g ↦ ?_⟩
  have h : x g + P t - A g (P t) = 0 := FormalGroupPoint.ext (ht g)
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

end Formal

#print axioms formal_parameter_hilbert90


section Parameters

open FormalGroupPoint

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsTopologicalRing R]
  [IsLinearTopology R R] [Fact (IsAdic (maximalIdeal R))]
local notation "𝔪" => maximalIdeal R

/-- Even in residue characteristic two, sufficiently deep nonzero points
are not fixed by negation. This supplies the auxiliary points required
by the general formal parametrization theorem. -/
private theorem formal_aux (C : WeierstrassCurve R) (P : FormalGroupPoint C 𝔪)
    (hne : P ≠ -P) :
    ∃ U : FormalGroupPoint C 𝔪, U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have hp : P.val ≠ 0 := by
    intro hp0
    have : P = 0 := FormalGroupPoint.ext hp0
    exact hne (by simp [this])
  have hd : {P.val}ᶜ ∈ 𝓝 (0 : R) :=
    isClosed_singleton.isOpen_compl.mem_nhds fun he ↦ hp (Eq.symm he)
  obtain ⟨k, _, hk⟩ := (Fact.out : IsAdic 𝔪).hasBasis_nhds_zero.mem_iff.mp hd
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (show ((2 : ℕ) : R) ≠ 0 from Nat.cast_ne_zero.mpr (by decide)) hπ
  have h2 : Ideal.span {((2 : ℕ) : R)} = 𝔪 ^ e := by
    rw [hu, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top, one_mul]
  let n := e + k + 1
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pow_ne_zero n (IsDiscreteValuationRing.not_a_field R))
  let U : FormalGroupPoint C 𝔪 := ⟨t, Ideal.pow_le_self (Nat.succ_ne_zero _) ht⟩
  have hU : U ∈ filtration C 𝔪 n := ht
  have hout : P ∉ filtration C 𝔪 n := fun h ↦
    (hk (Ideal.pow_le_pow_right (show k ≤ n by dsimp [n]; omega) h)) rfl
  refine ⟨U, fun he ↦ hout (he ▸ hU), fun he ↦ hout ((filtration C 𝔪 n).neg_mem_iff.mp
    (he ▸ hU)), fun he ↦ ht0 ?_⟩
  have hzero : 2 • U = 0 := by rw [two_nsmul]; exact (congrArg (U + ·) he).trans (add_neg_cancel U)
  have heq : (⟨U, hU⟩ : filtration C 𝔪 n) = 0 := by
    apply nsmul_filtration_injective h2 (show e < n by dsimp [n]; omega)
    apply Subtype.ext
    change 2 • U = 2 • (0 : FormalGroupPoint C 𝔪)
    rw [smul_zero, hzero]
  exact congrArg (fun Q : filtration C 𝔪 n ↦ Q.val.val) heq

end Parameters


open ValuativeRel

section IntegralTrace

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L]

private theorem trace_one_integer (ht : TauCeti.IsTamelyRamified F L) :
    ∃ a : 𝒪[L], ∑ g : Gal(L/F), g • a = 1 := by
  obtain ⟨a, ha⟩ := (TauCeti.intTrace_surjective_iff_isTamelyRamified F L).mpr ht 1
  refine ⟨a, Subtype.ext ?_⟩
  have h : Algebra.trace F L (a : L) = 1 := by
    rw [← Algebra.algebraMap_ofSubsemiring_apply 𝒪[L],
      ← Algebra.algebraMap_intTrace (A := 𝒪[F]), ha, map_one]
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [AlgEquiv.coe_smul_integerRing, ← trace_eq_sum_automorphisms, h, map_one,
    OneMemClass.coe_one]

end IntegralTrace

section LocalPoints
open Classical

variable {L : Type*} [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [CharZero L] [Fact (IsAdic 𝓂[L])]

local notation "v" => valuation L

/-- The formal parameter is a coordinate on the kernel for any integral model.
No smoothness of the reduced cubic is used. -/
private theorem formal_coordinates (E : WeierstrassCurve L) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral 𝒪[L] E] :
    ∃ (C : WeierstrassCurve 𝒪[L]) (j : FormalGroupPoint C 𝓂[L] →+ E.toAffine.Point),
      (∀ t, -(j t).xCoord / (j t).yCoord = (t.val : L)) ∧
      (∀ P : E.toAffine.Point, (P = 0 ∨ 1 < v P.xCoord) ↔ ∃ t, j t = P) := by
  obtain ⟨C, rfl⟩ := WeierstrassCurve.IsIntegral.integral (W := E) (R := 𝒪[L])
  let j := C.formalPointHom (S := L) 𝓂[L] (formal_aux C)
  let hI : IsAdic 𝓂[L] := Fact.out
  refine ⟨C, j, fun t ↦ C.neg_xCoord_div_yCoord_formalPoint (K := L) hI t.property,
    fun P ↦ ⟨?_, ?_⟩⟩
  · rintro (rfl | hP)
    · exact ⟨0, map_zero j⟩
    have hn : P ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨x, y, hs, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hn
    rw [Affine.Point.xCoord_some] at hP
    have hxy : v x < v y := Affine.valuation_x_lt_valuation_y v hs.left hP
    have hy : 1 < v y := hP.trans hxy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have ht : v (-x / y) < 1 := by
      rw [map_div₀, Valuation.map_neg]
      exact (div_lt_one₀ (zero_lt_one.trans hy)).mpr hxy
    have hu : v (-y⁻¹) < 1 := by
      rw [Valuation.map_neg, map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hy)).mpr hy
    let t : 𝒪[L] := ⟨-x / y, ht.le⟩
    let u : 𝒪[L] := ⟨-y⁻¹, hu.le⟩
    have htm : t ∈ 𝓂[L] := (Valuation.mem_maximalIdeal_iff _ v).mpr ht
    have hum : u ∈ 𝓂[L] := (Valuation.mem_maximalIdeal_iff _ v).mpr hu
    refine ⟨⟨t, htm⟩, C.formalPoint_eq_some (K := L) hI htm hum hs ?_ ?_⟩
    · change -x / y * y = -x
      exact div_mul_cancel₀ _ hy0
    · change -y⁻¹ * y = -1
      rw [neg_mul, inv_mul_cancel₀ hy0]
  · rintro ⟨t, rfl⟩
    rcases eq_or_ne t.val 0 with hz | hz
    · exact Or.inl (C.formalPoint_of_param_eq_zero hI t.property hz)
    right
    have he : (j t).xCoord * algebraMap 𝒪[L] L (t.val ^ 2 * C.formalUEval t.val) = 1 :=
      C.xCoord_formalPoint_mul_eq_one (K := L) hI t.property hz
    have hunit : v (C.formalUEval t.val : L) = 1 :=
      (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp
        (C.isUnit_formalUEval t.hasEval)
    have hsmall : v (t.val : L) ^ 2 < 1 :=
      pow_lt_one₀ zero_le ((Valuation.mem_maximalIdeal_iff _ v).mp t.property) two_ne_zero
    have hv := congrArg v he
    rw [Algebra.algebraMap_ofSubsemiring_apply] at hv
    push_cast [map_mul, map_pow, map_one] at hv
    rw [hunit, mul_one] at hv
    by_contra! hle
    exact hsmall.not_ge (hv ▸ mul_le_of_le_one_left' hle)

end LocalPoints


section Descent

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] [decL : DecidableEq L]

/-- Additive Hilbert 90 on the kernel of reduction of an integral elliptic
curve over a finite tamely ramified Galois extension of p-adic fields.
The kernel condition is expressed by the criterion of
`WeierstrassCurve.Affine.Point.reduction_eq_zero_iff`. -/
theorem formal_hilbert90_tame (ht : TauCeti.IsTamelyRamified F L)
    (W : WeierstrassCurve F) [W.IsElliptic] [WeierstrassCurve.IsIntegral 𝒪[F] W]
    (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ g h, c (g * h) = c g + Affine.Point.map g.toAlgHom (c h))
    (hred : ∀ g, c g = 0 ∨ 1 < valuation L (c g).xCoord) :
    ∃ y : (W⁄L).toAffine.Point, (y = 0 ∨ 1 < valuation L y.xCoord) ∧
      ∀ g : Gal(L/F), c g = Affine.Point.map g.toAlgHom y - y := by
  have hd : decL = Classical.typeDecidableEq L := Subsingleton.elim _ _
  subst decL
  classical
  let := IsTopologicalAddGroup.rightUniformSpace L
  have := isUniformAddGroup_of_addCommGroup (G := L)
  have : Fact (IsAdic 𝓂[L]) := ⟨TauCeti.isAdic_maximalIdeal L⟩
  have : WeierstrassCurve.IsIntegral 𝒪[L] (W⁄L) :=
    WeierstrassCurve.IsIntegral.baseChange (R := 𝒪[F]) (by
      ext z
      exact Valuation.HasExtension.val_algebraMap (vA := valuation L) z) W
  obtain ⟨C, j, hj, hjrange⟩ := formal_coordinates (W⁄L)
  have hjinj : Function.Injective j := by
    intro s t he
    apply FormalGroupPoint.ext
    apply Subtype.ext
    rw [← hj s, ← hj t, he]
  let B (g : Gal(L/F)) := Affine.Point.map (W' := W.toAffine) g.toAlgHom
  have hstable (g : Gal(L/F)) (t : FormalGroupPoint C 𝓂[L]) : ∃ u, j u = B g (j t) := by
    apply (hjrange _).mp
    rcases (hjrange (j t)).mpr ⟨t, rfl⟩ with hz | hz
    · exact Or.inl (by rw [hz, map_zero])
    right
    dsimp only [B]
    rw [Affine.Point.xCoord_map]
    exact (g.valuation_eq _).symm ▸ hz
  choose f hf using hstable
  let A (g : Gal(L/F)) : FormalGroupPoint C 𝓂[L] →+ FormalGroupPoint C 𝓂[L] :=
    { toFun := f g
      map_zero' := hjinj (by rw [hf, map_zero, map_zero])
      map_add' := fun s t ↦ hjinj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  have hA (g : Gal(L/F)) (t : FormalGroupPoint C 𝓂[L]) : (A g t).val = g • t.val := by
    apply Subtype.ext
    change ((f g t).val : L) = ((g • t.val : 𝒪[L]) : L)
    rw [← hj, hf, AlgEquiv.coe_smul_integerRing, ← hj t, map_div₀, map_neg]
    simp only [B, Affine.Point.xCoord_map, Affine.Point.yCoord_map, AlgEquiv.coe_toAlgHom]
  choose x hx using fun g ↦ (hjrange _).mp (hred g)
  have hxc (g h : Gal(L/F)) : x (g*h) = x g + A g (x h) := by
    apply hjinj
    change j (x (g*h)) = j (x g + f g (x h))
    rw [map_add, hf, hx, hx, hx, hc]
    rfl
  obtain ⟨a, ha⟩ := trace_one_integer ht
  have hs (g : Gal(L/F)) : Continuous fun z : 𝒪[L] ↦ g • z :=
    (g.continuous_of_valuativeExtension.comp continuous_subtype_val).subtype_mk _
  obtain ⟨y, hy⟩ := formal_parameter_hilbert90 A hA a ha hs x hxc
  refine ⟨j y, (hjrange _).mpr ⟨y, rfl⟩, fun g ↦ ?_⟩
  rw [← hx g, hy, map_sub]
  exact congrArg (· - j y) (hf g y)

/-- Additive Hilbert 90 on the formal subgroup for an unramified extension.
This includes bad reduction and residue characteristic two. -/
theorem formal_hilbert90 [TauCeti.IsUnramified F L]
    (W : WeierstrassCurve F) [W.IsElliptic] [WeierstrassCurve.IsIntegral 𝒪[F] W]
    (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ g h, c (g * h) = c g + Affine.Point.map g.toAlgHom (c h))
    (hred : ∀ g, c g = 0 ∨ 1 < valuation L (c g).xCoord) :
    ∃ y : (W⁄L).toAffine.Point, (y = 0 ∨ 1 < valuation L y.xCoord) ∧
      ∀ g : Gal(L/F), c g = Affine.Point.map g.toAlgHom y - y :=
  formal_hilbert90_tame (TauCeti.IsUnramified.isTamelyRamified F L) W c hc hred

#print axioms formal_hilbert90

end Descent

end PrimeTwists.Descent
