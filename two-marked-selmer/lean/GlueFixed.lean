import GlueGalois

/-! # Effective transformations descend along algebraic closure

Choose one nonzero coordinate in each of the first three matrices and make
these coordinates one. Their compensating scalar goes in the fourth slot.
This fixes a unique lift in the chosen chart, allowing coefficientwise
Galois descent with no appeal to cohomological vanishing.
-/

open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

namespace G'
variable {K L : Type} [CommRing K] [CommRing L]

def scale (g : G' K) (c : Fin 4 → K) (hc : ∏ i, c i = 1) : G' K where
  val i := c i • g.val i
  property := by
    rw [factor_eq_prod]
    simp only [det_smul, Finset.prod_mul_distrib, Finset.prod_pow, hc, one_pow, one_mul]
    exact (factor_eq_prod _).symm.trans g.property

@[simp] theorem project_scale (g : G' K) (c : Fin 4 → K) (hc : ∏ i, c i = 1) :
    project (scale g c hc) = project g :=
  (project_eq _ _).mpr ⟨c,hc,fun _ => rfl⟩

theorem lift_exists (f : K →+* L) (hf : Function.Injective f) (g : G' L)
    (h : ∀ i j k, g.val i j k ∈ Set.range f) :
    ∃ v : G' K, map f v = g := by
  choose b hb using h
  let m : Fin 4 → Small K := fun i => Matrix.of (b i)
  have hm (i : Fin 4) : f.mapMatrix (m i) = g.val i := Matrix.ext (hb i)
  have he : factor m = 1 := by
    apply hf
    rw [factor_eq_prod, map_prod, map_one]
    simp_rw [RingHom.map_det, hm]
    exact (factor_eq_prod _).symm.trans g.property
  exact ⟨⟨m,he⟩, G'.ext (funext hm)⟩

end G'

section Normalize
variable {F : Type} [Field F]

theorem normalized_lift (g : G F) : ∃ (u : G' F) (j k : Fin 4 → Fin 2),
    project u = g ∧ ∀ i : Fin 4, i ≠ 3 → u.val i (j i) (k i) = 1 := by
  obtain ⟨u,rfl⟩ := project_surjective g
  have he (i : Fin 4) : ∃ j k, u.val i j k ≠ 0 := by
    by_contra! h
    have hz : u.val i = 0 := Matrix.ext h
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (u.isUnit_det i)).ne_zero hz
  choose j k hj using he
  let b (i : Fin 4) := u.val i (j i) (k i)
  let c (i : Fin 4) := if i = 3 then b 0 * b 1 * b 2 else (b i)⁻¹
  have hc : ∏ i, c i = 1 := by
    have hb (i : Fin 4) : b i ≠ 0 := hj i
    norm_num [Fin.prod_univ_four, c]
    field_simp [hb]
  refine ⟨u.scale c hc,j,k,u.project_scale c hc,fun i hi => ?_⟩
  change c i * b i = _
  rw [show c i = (b i)⁻¹ from ite_eq_right hi, inv_mul_cancel₀ (hj i)]

theorem normalized_equal {u v : G' F} (j k : Fin 4 → Fin 2)
    (hu : ∀ i : Fin 4, i ≠ 3 → u.val i (j i) (k i) = 1)
    (hv : ∀ i : Fin 4, i ≠ 3 → v.val i (j i) (k i) = 1)
    (he : project u = project v) : u = v := by
  obtain ⟨c,hc,hs⟩ := (project_eq _ _).mp he
  have hon (i : Fin 4) (hi : i ≠ 3) : c i = 1 := by
    have h := hu i hi
    rwa [hs, Matrix.smul_apply, smul_eq_mul, hv i hi, mul_one] at h
  rw [Fin.prod_univ_four, hon 0 (by decide), hon 1 (by decide), hon 2 (by decide),
    one_mul, one_mul, one_mul] at hc
  ext1
  funext i
  have h : c i = 1 := by
    by_cases hi : i = 3
    · rwa [hi]
    · exact hon i hi
  rw [hs,h,one_smul]
end Normalize

variable (K : Type) [Field K] [CharZero K]
local notation "Kbar" => AlgebraicClosure K

theorem χ_fixed_iff (B : Mat Kbar) :
    (∀ σ, χ K σ B = B) ↔ ∃ b : Mat K, (algebraMap K Kbar).mapMatrix b = B := by
  constructor
  · intro h
    have he (i j : Fin 4) : B i j ∈ Set.range (algebraMap K Kbar) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
        congrArg (fun b : Mat Kbar => b i j) (h σ)
    choose b hb using he
    exact ⟨Matrix.of b,Matrix.ext hb⟩
  · rintro ⟨b,rfl⟩ σ
    exact Matrix.ext fun i j => σ.commutes (b i j)

theorem γ_fixed_iff (g : G Kbar) :
    (∀ σ, γ K σ g = g) ↔ ∃ m : G K, G.map (algebraMap K Kbar) m = g := by
  constructor
  · intro h
    obtain ⟨u,j,k,rfl,hu⟩ := normalized_lift g
    have hl (σ : Kbar ≃ₐ[K] Kbar) : G'.map σ.toAlgHom.toRingHom u = u := by
      apply normalized_equal j k _ hu
      · rw [← G.map_project]
        exact h σ
      · intro i hi
        change σ (u.val i (j i) (k i)) = _
        rw [hu i hi, map_one]
    have he (i : Fin 4) (r s : Fin 2) : u.val i r s ∈ Set.range (algebraMap K Kbar) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
        congrArg (fun v : G' Kbar => v.val i r s) (hl σ)
    obtain ⟨v,hv⟩ := G'.lift_exists _ (algebraMap K Kbar).injective u he
    exact ⟨project v, by rw [G.map_project, hv]⟩
  · rintro ⟨m,rfl⟩ σ
    rw [γ_apply, G.map_map]
    exact congrArg (fun f : K →+* Kbar => G.map f m) (RingHom.ext (fun a => σ.commutes a))

end TwoMarked.Orbit
