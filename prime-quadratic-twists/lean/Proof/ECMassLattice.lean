import ECMassRegion

/-!
# Counting integral vectors in dilated ellipsoids

For n > 0, division by n identifies the integral vectors with the points
of the mesh (1/n)ℤᵈ in the fixed region. The lattice Riemann sum theorem
then applies in every finite dimension, including dimension zero.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open Matrix Filter MeasureTheory
open scoped Classical Pointwise Topology

variable {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)

private theorem scaled_mem (hn : 0 < n) (x : Fin d → ℤ) :
    (n : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ x) ∈ region A ↔
      x ⬝ᵥ (A *ᵥ x) ≤ 2 * (n : ℤ)^2 := by
  have hcast : ((x ⬝ᵥ (A *ᵥ x) : ℤ) : ℝ) =
      (Int.castRingHom ℝ ∘ x) ⬝ᵥ (realGram A *ᵥ (Int.castRingHom ℝ ∘ x)) := by
    change Int.castRingHom ℝ (x ⬝ᵥ (A *ᵥ x)) = _
    rw [RingHom.map_dotProduct,
      show Int.castRingHom ℝ ∘ (A *ᵥ x) = realGram A *ᵥ (Int.castRingHom ℝ ∘ x) from
        funext (RingHom.map_mulVec _ _ _)]
  rw [region, Set.mem_ofPred_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), ← hcast,
    mul_comm _ (2 : ℝ)]
  norm_cast

private abbrev grid (n : ℕ) : Set (Fin d → ℝ) :=
  region A ∩ (n : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

private def scaled_equiv (hn : 0 < n) : Ellipsoid A n ≃ ↥(grid A n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let j : Ellipsoid A n → ↥(grid A n) := fun x =>
    ⟨(n : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ x.val), (scaled_mem A hn _).mpr x.property,
      Set.smul_mem_smul_set (by
        rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
        exact fun i => ⟨x.val i, by rw [Pi.basisFun_repr]; rfl⟩)⟩
  refine Equiv.ofBijective j ⟨?_, ?_⟩
  · intro x y he
    have h : (n : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ x.val) =
        (n : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ y.val) := congrArg Subtype.val he
    have h' := (smul_right_injective _ (inv_ne_zero hn')) h
    exact Subtype.ext (funext fun i => Int.cast_injective (α := ℝ) (congrFun h' i))
  · intro u
    obtain ⟨v, hv, hvu⟩ := u.property.2
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem] at hv
    simp_rw [Pi.basisFun_repr] at hv
    choose x hx using hv
    have he : (n : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ x) = u.val := by
      rw [show Int.castRingHom ℝ ∘ x = v from funext hx]
      exact hvu
    refine ⟨⟨x, (scaled_mem A hn x).mp ?_⟩, Subtype.ext he⟩
    exact he.symm ▸ u.property.1

theorem ellipsoid_count (hb : Bornology.IsBounded (region A))
    (hm : MeasurableSet (region A)) (hf : volume (frontier (region A)) = 0) :
    (∀ n : ℕ, 0 < n → Finite (Ellipsoid A n)) ∧
      Tendsto (fun n : ℕ => (Nat.card (Ellipsoid A n) : ℝ) / (n : ℝ)^d)
        atTop (𝓝 (volume.real (region A))) := by
  constructor
  · intro n hn
    have h : (grid A n).Finite := by
      rw [grid, ← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero (by positivity))]
      exact ZSpan.setFinite_inter _ hb
    have : Finite ↥(grid A n) := h
    exact Finite.of_injective (scaled_equiv A hn) (scaled_equiv A hn).injective
  · refine (tendsto_card_div_pow_atTop_volume (region A) hb hm hf).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Fintype.card_fin, Nat.card_congr (scaled_equiv A hn)]

#print axioms ellipsoid_count

end PrimeTwists.Elliptic.Mass
