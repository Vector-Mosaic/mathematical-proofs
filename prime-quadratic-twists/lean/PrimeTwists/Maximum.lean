module

public import PrimeTwists.ThetaMaximum
public import PrimeTwists.ComplexAdic

@[expose] public section

/-!
# An extremal trace in one quadratic signature

The two-adic complex field has nondiscrete value group. Instead of
minimizing valuations over infinitely many Fourier coefficients, maximize
the norm of a continuous trace functional on a compact signature fibre.
The integral span bound controls every coefficient in the progression.
The nonarchimedean norm is locally constant off zero. This transfers an
exact extremum to a whole conjugacy class in a finite quotient.
-/

noncomputable section
namespace PrimeTwists
open ComplexAdic

local instance : ContinuousSMul R B := by
  refine ⟨?_⟩
  change Continuous (fun p : R × B => (p.1 : B) * p.2)
  exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd

variable {H I : Type*} [CommGroup H] [Fintype I] {D : Prescription GQ H}

/-- The signature selected by a prescription is clopen. Its complement
is a union of the other open fibres, even without a topology on H. -/
private theorem compact_signature (D : Prescription GQ H) :
    IsCompact {g | D.χ g = D.s} := by
  have h : IsClosed {g | D.χ g = D.s} := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro g hg
    refine ⟨_, ?_, D.open_fibres (D.χ g), rfl⟩
    exact fun x hx hxs => hg ((show D.χ x = D.χ g from hx).symm.trans hxs)
  exact h.isCompact

private def normBound (r : ℝ) (hr : 0 ≤ r) : Submodule R B where
  carrier := {x | ‖x‖ ≤ r}
  zero_mem' := by
    change ‖(0 : B)‖ ≤ r
    rwa [norm_zero]
  add_mem' := fun {x y} hx hy =>
    (PadicComplex.isNonarchimedean 2 x y).trans (max_le hx hy)
  smul_mem' := by
    intro a x hx
    change ‖(a : B) * x‖ ≤ r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((integral_iff _).mp a.property)).trans hx

/-- Adjoin zero so that this upper bound also exists if the signature
has empty preimage. The positive case supplies an actual maximizing g. -/
theorem Spectrum.maximum_bound (E : Spectrum R I D)
    (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (L : (I → R) →ₗ[R] B) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ n, D.allowed n → ‖L (E.a n)‖ ≤ r) ∧
      (∀ g, D.χ g = D.s → ‖L (E.traces g)‖ ≤ r) ∧
      (0 < r → ∃ g, D.χ g = D.s ∧ ‖L (E.traces g)‖ = r) := by
  let f : GQ → ℝ := fun g => ‖L (E.traces g)‖
  let T : Set ℝ := insert 0 (f '' {g | D.χ g = D.s})
  have ht : IsCompact T :=
    ((compact_signature D).image (E.continuous_trace_eval hρ L).norm).insert 0
  have h0 : 0 ∈ T := Set.mem_insert _ _
  obtain ⟨r, hr, hm⟩ := ht.exists_isMaxOn ⟨0, h0⟩ (continuous_id.continuousOn)
  have hr0 : 0 ≤ r := hm h0
  have hmax (g) (hg : D.χ g = D.s) : ‖L (E.traces g)‖ ≤ r :=
    hm (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
  refine ⟨r, hr0, ?_, hmax, ?_⟩
  · intro n hn
    change E.a n ∈ (normBound r hr0).comap L
    refine (Submodule.span_le.mpr ?_) (E.span hn)
    rintro _ ⟨g, hg, rfl⟩
    exact hmax g hg
  · intro hrp
    rcases Set.mem_insert_iff.mp hr with hrz | hgr
    · exact (hrp.ne' hrz).elim
    exact hgr

/-- Transfer the exact positive maximum by a strict neighbourhood of
one trace value. Equality of traces on conjugates makes it invariant. -/
theorem Spectrum.maximum_class (E : Spectrum R I D)
    (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (L : (I → R) →ₗ[R] B)
    (hf : D.frob = frob) {r : ℝ} (hr : 0 < r)
    (hmax : ∀ g, D.χ g = D.s → ‖L (E.traces g)‖ ≤ r)
    (hatt : ∃ g, D.χ g = D.s ∧ ‖L (E.traces g)‖ = r) :
    ChebotarevClass (fun p => D.allowed p ∧ ‖L (E.a p)‖ = r) := by
  obtain ⟨g, hg, heq⟩ := hatt
  let y := L (E.traces g)
  let U : Set GQ := {x | D.χ x = D.s ∧ ‖y - L (E.traces x)‖ < r}
  have ho : IsOpen U := (D.open_fibres D.s).inter (isOpen_lt
    (continuous_const.sub (E.continuous_trace_eval hρ L)).norm continuous_const)
  have hc : ∀ x z, x ∈ U → z*x*z⁻¹ ∈ U := by
    rintro x z ⟨hx, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_comm (D.χ z), mul_inv_cancel_right, hx]
    · rwa [E.class_function]
  have hu : g ∈ U := ⟨hg, by simpa [y] using hr⟩
  obtain ⟨N, hnorm, hopen, hfi, hclass⟩ := class_inside U ho hc g hu
  apply OnClass.arithmetic
  refine ⟨D.M, (Nat.zero_lt_of_lt D.big).ne', N, hnorm, hopen, hfi, g, ?_⟩
  intro p hp hcop hmem
  rw [← hf] at hmem
  obtain ⟨hs, hlt⟩ := hclass (D.frob p) hmem
  have hap : D.allowed p := ⟨hcop, (D.good p hp hcop).symm.trans hs⟩
  refine ⟨hap, ?_⟩
  rw [E.prime p hp hcop]
  apply le_antisymm (hmax _ hs)
  let x := L (E.traces (D.frob p))
  have he : r ≤ max ‖y - x‖ ‖x‖ := by
    calc
      r = ‖y‖ := heq.symm
      _ = ‖y - x + x‖ := by rw [sub_add_cancel]
      _ ≤ _ := PadicComplex.isNonarchimedean 2 _ _
  exact (le_max_iff.mp he).resolve_left (not_le.mpr hlt)

/-- Exact norm transfer for the coefficients of a unary theta product.
The stride M may be any positive multiple of the signature modulus;
extra primes in M do not exclude a single index from the comparison. -/
theorem Spectrum.theta_class (E : Spectrum R I D)
    (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (L : (I → R) →ₗ[R] B)
    (hf : D.frob = frob) {M : ℕ} (hM : 0 < M) (hd : D.M ∣ M)
    (F : ℕ → B) (hexp : ∀ n, D.allowed n → thetaMix M F n = L (E.a n))
    (hw : ∃ n, D.allowed n ∧ F n ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ n, D.allowed n → ‖F n‖ ≤ r) ∧
      ChebotarevClass (fun p => D.allowed p ∧ ‖F p‖ = r) := by
  obtain ⟨r, hr, hb, hmax, hatt⟩ := E.maximum_bound hρ L
  have hb' (n) (hn : D.allowed n) : ‖thetaMix M F n‖ ≤ r := by
    rw [hexp n hn]
    exact hb n hn
  obtain ⟨hF, he⟩ := theta_maximum hM hd F r hr hb'
  obtain ⟨n, hn, hnz⟩ := hw
  have hr' := lt_of_lt_of_le (norm_pos_iff.mpr hnz) (hF n hn)
  refine ⟨r, hr', hF, (E.maximum_class hρ L hf hr' hmax (hatt hr')).mono ?_⟩
  rintro p _ ⟨hp, hpr⟩
  exact ⟨hp, he p hp ((congrArg norm (hexp p hp)).trans hpr)⟩

#print axioms Spectrum.theta_class
#print axioms Spectrum.maximum_bound
#print axioms Spectrum.maximum_class

end PrimeTwists
