import ECMassBase
import ECFour
import ECMatrix

/-!
# A rank bound for maps between elliptic curves

Choose endomorphisms whose Tate matrices span the represented algebra
over the 2-adic field. Pairing with them by trace gives integral
coordinates. If all coordinates of a matrix vanish, its trace and the
trace of its square vanish. In dimension two this forces determinant
zero, so the endomorphism is zero by the degree formula.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny Matrix Module
open scoped Classical WeierstrassCurve

private theorem det_of_traces {L : Type} [Field L] [CharZero L]
    (A : Matrix (Fin 2) (Fin 2) L) (ht : A.trace = 0) (hs : (A * A).trace = 0) :
    A.det = 0 := by
  have hh : 2 * A.det = A.trace ^ 2 - (A * A).trace := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [ht, hs] at hh
  exact (mul_eq_zero.mp (hh.trans (by ring))).resolve_left two_ne_zero

private theorem trace_bound {L R X : Type} [Field L] [CharZero L] [Ring R] [AddCommGroup X]
    (ρ : R →+* Matrix (Fin 2) (Fin 2) L) (hd : ∀ z, (ρ z).det = 0 → z = 0)
    (t : R → ℤ) (ht : ∀ z, (ρ z).trace = (t z : L))
    (j : X →ₗ[ℤ] R) (hj : Function.Injective j) :
    ∃ d : ℕ, d ≤ 4 ∧ Nonempty (Basis (Fin d) ℤ X) := by
  obtain ⟨ι, u, _, hs, hi⟩ := exists_linearIndependent' L ρ
  have : Finite ι := hi.finite
  let : Fintype ι := Fintype.ofFinite _
  have hι : Fintype.card ι ≤ 4 := by
    simpa [Module.finrank_matrix] using hi.fintype_card_le_finrank
  have hadd (x y : R) : t (x + y) = t x + t y := by
    apply Int.cast_injective (α := L)
    rw [Int.cast_add, ← ht, ← ht, ← ht, map_add, trace_add]
  let g : R →ₗ[ℤ] (ι → ℤ) :=
    (AddMonoidHom.mk' (fun z : R => fun i => t (u i * z)) (by
      intro x y
      funext i
      exact (congrArg t (mul_add (u i) x y)).trans (hadd _ _))).toIntLinearMap
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    let f := (traceLinearMap (Fin 2) L L).comp (LinearMap.mulRight L (ρ z))
    have hk : Submodule.span L (Set.range ρ) ≤ LinearMap.ker f := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (ρ (u i) * ρ z).trace = 0
      rw [← map_mul, ht]
      change (g z i : L) = 0
      rw [hz, Pi.zero_apply, Int.cast_zero]
    have he (x : R) : (ρ x * ρ z).trace = 0 :=
      LinearMap.mem_ker.mp (hk (Submodule.subset_span (Set.mem_range_self x)))
    apply hd
    exact det_of_traces _ (by simpa only [map_one, one_mul] using he 1) (he z)
  let k := g.comp j
  have hk : Function.Injective k := hg.comp hj
  have : Module.Finite ℤ X := Module.Finite.of_injective k hk
  have : Module.Free ℤ X := Module.Free.of_equiv (LinearEquiv.ofInjective k hk).symm
  refine ⟨finrank ℤ X, ?_, ⟨finBasis ℤ X⟩⟩
  refine le_trans ?_ hι
  simpa only [finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hk

variable {K : Type} [Field K]

/-- A nonzero map gives an injection by postcomposition with its dual.
For a trivial group of maps the zero map is already injective. -/
private theorem intoEndo (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] :
    ∃ j : Maps W V →ₗ[ℤ] Endo W, Function.Injective j := by
  by_cases h : ∃ f : Maps W V, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    obtain ⟨φ, rfl⟩ := f.eq_zero_or_exists_ofIsogeny.resolve_left hf
    refine ⟨(Hom.compLeftHom (Hom.ofIsogeny φ.dual)).toIntLinearMap, ?_⟩
    apply (injective_iff_map_eq_zero _).mpr
    exact fun _ hz => (Hom.comp_eq_zero_iff.mp hz).resolve_left (Hom.ofIsogeny_ne_zero _)
  · push Not at h
    exact ⟨0, fun x y _ => (h x).trans (h y).symm⟩

/-- The integral group of maps has a basis of size at most four. -/
theorem rank_bound [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 3 < p)
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] :
    ∃ d : ℕ, d ≤ 4 ∧ Nonempty (Basis (Fin d) ℤ (Maps W V)) := by
  have htwo : ((2 : ℕ) : K) ≠ 0 := fun h =>
    (not_le.mpr (by omega : 2 < p)) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff K p 2).mp h))
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy 2 htwo
  obtain ⟨M⟩ := matrices W htwo b.equivFun.symm
  obtain ⟨j, hj⟩ := intoEndo W V
  refine trace_bound (liftRep M) ?_ intTrace (liftRep_trace M) j hj
  intro z hz
  rw [liftRep_det, Nat.cast_eq_zero] at hz
  exact (Hom.degree_eq_zero_iff z).mp hz

#print axioms rank_bound
end PrimeTwists.Elliptic.Mass
