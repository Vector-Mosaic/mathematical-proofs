import GlueAdeles
import GlueScalar

/-!
# Integral equivalence detected at all finite places

A tuple of rational matrices may fail to be integral even when its effective
class is integral. The correcting scalars have product one locally. Multiplying
their prime powers gives rational scalars with the same constraint.
-/
open TwoMarked.Orbit Filter
noncomputable section
namespace TwoMarked.Glue

theorem lift_integral_cofinite (g : G' ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, G'.map (place p) g ∈ integral p.val := by
  simp only [mem_integral,G'.val_map]
  apply eventually_all.mpr
  intro i
  have h : ∀ᶠ p : Nat.Primes in cofinite, ∀ j k,
      ‖(place p).mapMatrix (g.val i) j k‖ ≤ 1 :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_integral _
  filter_upwards [h, eventually_unit (g.isUnit_det i).ne_zero] with p hp hd
  exact ⟨hp, by rw [← RingHom.map_det]; exact hd⟩

theorem integral_cofinite (g : G ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, G.map (place p) g ∈ K p.val := by
  obtain ⟨u,rfl⟩ := project_surjective g
  filter_upwards [lift_integral_cofinite u] with p hp
  rw [G.map_project]
  exact project_mem_K hp

theorem mapped_lift_integral (g : G' ℤ) (p : Nat.Primes) :
    G'.map (Int.castRingHom (Local p)) g ∈ integral p.val := by
  refine mem_integral.mpr fun i => ⟨fun j k => Padic.norm_int_le_one _, ?_⟩
  rw [G'.val_map, ← RingHom.map_det]
  rcases Int.isUnit_iff.mp (g.isUnit_det i) with h|h <;> simp [h]

def Γ : Subgroup (G ℚ) := (G.map (Int.castRingHom ℚ)).range

theorem mem_Γ {g : G ℚ} : g ∈ Γ ↔ ∃ u : G ℤ, G.map (Int.castRingHom ℚ) u = g := Iff.rfl

theorem integral_projected (u : G' ℚ)
    (h : ∀ p : Nat.Primes, G'.map (place p) u ∈ integral p.val) :
    project u ∈ Γ := by
  have he (i j k) : u.val i j k ∈ Set.range (Int.castRingHom ℚ) := by
    exact ⟨_, int_of_all_integral _ fun p => (mem_integral.mp (h p) i).1 j k⟩
  obtain ⟨v,hv⟩ := G'.lift_exists _ Int.cast_injective u he
  exact mem_Γ.mpr ⟨project v, by rw [G.map_project, hv]⟩

theorem integral_rescale (u : G' ℚ)
    (h : ∀ p : Nat.Primes, G.map (place p) (project u) ∈ K p.val) :
    ∃ v : G' ℚ, project v = project u ∧
      ∀ p : Nat.Primes, G'.map (place p) v ∈ integral p.val := by
  classical
  have hh (p : Nat.Primes) : ∃ c : Fin 4 → Local p, ∏ i, c i = 1 ∧
      ∀ i, LocalUnit (c i • (G'.map (place p) u).val i) := by
    obtain ⟨v,hv,he⟩ := mem_K.mp (h p)
    rw [G.map_project] at he
    obtain ⟨c,hc,hs⟩ := (project_eq _ _).mp he
    exact ⟨c,hc,fun i => by rw [← hs]; exact mem_integral.mp hv i⟩
  choose c hc hs using hh
  let S := (eventually_cofinite.mp (lift_integral_cofinite u)).toFinset
  let b := fun i => scalar S (fun p => c p i)
  have hb : ∏ i, b i = 1 := four_scalars_prod S (fun i p => c p i) (fun p _ => hc p)
  refine ⟨u.scale b hb, u.project_scale b hb, fun p => mem_integral.mpr (fun i => ?_)⟩
  have he : (G'.map (place p) (u.scale b hb)).val i =
      (place p (b i)) • (G'.map (place p) u).val i := by
    ext j k
    exact map_mul (place p) _ _
  rw [he]
  by_cases hp : p ∈ S
  · have hn : c p i ≠ 0 := Finset.prod_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
      i (Finset.mem_univ _)
    have e : ‖place p (b i) / c p i‖ = 1 := by
      rw [norm_div, show ‖place p (b i)‖ = ‖c p i‖ from scalar_norm (fun q => c q i) hp hn,
        div_self (norm_ne_zero_iff.mpr hn)]
    have hunit := (hs p i).smul e
    rwa [smul_smul, div_mul_cancel₀ _ hn] at hunit
  · have hm : G'.map (place p) u ∈ integral p.val := by simpa [S] using hp
    exact (mem_integral.mp hm i).smul (scalar_norm_out (fun q => c q i) hp)

theorem local_global (g : G ℚ) :
    g ∈ Γ ↔ ∀ p : Nat.Primes, G.map (place p) g ∈ K p.val := by
  constructor
  · intro h p
    obtain ⟨v,rfl⟩ := mem_Γ.mp h
    obtain ⟨u,rfl⟩ := project_surjective v
    rw [G.map_map, RingHom.ext_int ((place p).comp (Int.castRingHom ℚ)) (Int.castRingHom (Local p)), G.map_project]
    exact project_mem_K (mapped_lift_integral u p)
  · intro h
    obtain ⟨u,rfl⟩ := project_surjective g
    obtain ⟨v,hv,hi⟩ := integral_rescale u h
    rw [← hv]
    exact integral_projected v hi

end TwoMarked.Glue
