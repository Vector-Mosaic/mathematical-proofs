import GlueTriangle
import GlueMap

/-! # Solving a finite system of row-lattice conditions -/

open TwoMarked.Orbit Filter
noncomputable section
namespace TwoMarked.Glue

abbrev place (p : Nat.Primes) := Rat.castHom (Local p)

theorem glue_one (S : Finset Nat.Primes) (m : (p : Nat.Primes) → Orbit.Small (Local p))
    (hm : ∀ p, (m p).det ≠ 0) :
    ∃ u : Orbit.Small ℚ, u.det = scalar S (fun p => (m p).det) ∧
      (∀ p ∈ S, LocalUnit ((place p).mapMatrix u * (m p)⁻¹)) ∧
      ∀ p ∉ S, LocalUnit ((place p).mapMatrix u) := by
  let a := scalar S (fun p => pivot (m p))
  let d := scalar S (fun p => (m p).det) / a
  have ha : a ≠ 0 := (scalar_pos _ _).ne'
  have hd : a * d = scalar S (fun p => (m p).det) := mul_div_cancel₀ _ ha
  have h (p : Nat.Primes) : ∃ w : Local p, p ∈ S →
      ∀ z : Local p, ‖z - w‖ ≤ 1 →
        LocalUnit (triangle (place p a) (place p d) z * (m p)⁻¹) := by
    by_cases hp : p ∈ S
    · obtain ⟨w,hw⟩ := normalize (m := m p) (a := place p a) (d := place p d) (hm p)
        (scalar_norm (fun q => pivot (m q)) hp (pivot_ne (hm p))) (by
          rw [← map_mul, hd]
          exact scalar_norm (fun q => (m q).det) hp (hm p))
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun he => (hp he).elim⟩
  choose w hw using h
  obtain ⟨z,hz,ho⟩ := approximate S w
  refine ⟨triangle a d z, by rw [det_triangle, hd], fun p hp => ?_,fun p hp => ?_⟩
  · rw [map_triangle]
    exact hw p hp _ (hz p hp)
  · have hn : ‖place p a‖ = 1 := scalar_norm_out _ hp
    have hn' : ‖place p d‖ = 1 := by
      have h1 : ‖place p (a*d)‖ = 1 := by rw [hd]; exact scalar_norm_out _ hp
      rwa [map_mul, norm_mul, hn, one_mul] at h1
    rw [map_triangle]
    exact triangle_unit hn hn' (ho p hp)

/-- A finite set of prescribed lifted cosets, and the integral subgroup elsewhere.
Their rational representative has determinant product exactly one because the
individual determinants are the prescribed positive products of prime powers. -/
theorem glue_lifts (S : Finset Nat.Primes) (g : (p : Nat.Primes) → G' (Local p)) :
    ∃ u : G' ℚ, (∀ p ∈ S, G'.map (place p) u * (g p)⁻¹ ∈ integral p.val) ∧
      ∀ p ∉ S, G'.map (place p) u ∈ integral p.val := by
  choose u hu h₁ h₂ using fun i => glue_one S (fun p => (g p).val i)
    (fun p => ((g p).isUnit_det i).ne_zero)
  have he : factor u = 1 := by
    rw [factor_eq_prod]
    simp_rw [hu]
    apply four_scalars_prod
    intro p _
    exact (factor_eq_prod _).symm.trans (g p).property
  refine ⟨⟨u,he⟩,fun p hp => ?_,fun p hp => ?_⟩
  · exact mem_integral.mpr (fun i => h₁ i p hp)
  · exact mem_integral.mpr (fun i => h₂ i p hp)

theorem glue_finite (S : Finset Nat.Primes) (g : (p : Nat.Primes) → G (Local p)) :
    ∃ u : G ℚ, (∀ p ∈ S, G.map (place p) u * (g p)⁻¹ ∈ K p.val) ∧
      ∀ p ∉ S, G.map (place p) u ∈ K p.val := by
  obtain ⟨u,hu,ho⟩ := glue_lifts S (fun p => G.repr (g p))
  refine ⟨project u,fun p hp => ?_,fun p hp => ?_⟩
  · have h := project_mem_K (hu p hp)
    rwa [map_mul,map_inv,G.project_repr, ← G.map_project] at h
  · rw [G.map_project]
    exact project_mem_K (ho p hp)

/-- Right cosets of K, in accordance with the left action on tensors. -/
theorem glue (g : (p : Nat.Primes) → G (Local p))
    (hg : ∀ᶠ p in cofinite, g p ∈ K p.val) :
    ∃ u : G ℚ, ∀ p, G.map (place p) u * (g p)⁻¹ ∈ K p.val := by
  classical
  let S := (eventually_cofinite.mp hg).toFinset
  obtain ⟨u,hu,ho⟩ := glue_finite S g
  refine ⟨u,fun p => ?_⟩
  by_cases hp : p ∈ S
  · exact hu p hp
  have hm : g p ∈ K p.val := by simpa [S] using hp
  exact (K p.val).mul_mem (ho p hp) ((K p.val).inv_mem hm)

end TwoMarked.Glue
