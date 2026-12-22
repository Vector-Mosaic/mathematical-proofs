import ObstructionSplit

/-!
# Combining the four projective splittings

A product-one scalar relation must be preserved. A one-dimensional
semilinear descent removes the product of the four errors. The product
of determinants then lies in the base field, where a single diagonal
matrix corrects it to one.
-/

noncomputable section
open Filter Topology TwoMarked.Selmer
open TwoMarked.Orbit (G' project project_eq γ)
namespace TwoMarked.Obstruction

abbrev GroupK := Orbit.G K

def LocalTrivial (c : G → GroupK) (F : Type) [Field F] [CharZero F] : Prop :=
  ∃ u : Orbit.G (AlgebraicClosure F), ∀ τ : LocalGroup F,
    Orbit.G.map (embedding F).toRingHom (c (restrict F τ)) = u⁻¹ * γ F τ u

theorem scalar_descent (d : G → K) (hd : ∀ σ, d σ ≠ 0)
    (h : ∀ σ τ, d (σ*τ) = d σ * σ (d τ)) (hl : ∀ᶠ σ in 𝓝 1, d σ = d 1) :
    ∃ z : K, z ≠ 0 ∧ ∀ σ : G, σ z = z * d σ := by
  have hd1 : d 1 = 1 := by
    apply mul_left_cancel₀ (hd 1)
    simpa only [one_mul,mul_one,AlgEquiv.one_apply] using (h 1 1).symm
  let A : SemiAction K := {
    act := fun σ => {
      toFun := fun x => (d σ)⁻¹ * σ x
      map_zero' := by simp
      map_add' := fun _ _ => by simp [mul_add] }
    one := fun v => by change (d 1)⁻¹ * v = v; rw [hd1,inv_one,one_mul]
    mul := fun σ τ v => by
      change (d (σ*τ))⁻¹ * σ (τ v) = (d σ)⁻¹ * σ ((d τ)⁻¹ * τ v)
      rw [h,map_mul,map_inv₀,mul_inv]
      ring
    semilinear := fun σ t v => by
      change (d σ)⁻¹ * σ (t*v) = σ t * ((d σ)⁻¹ * σ v)
      rw [map_mul]; ring
    locally := fun v => by
      filter_upwards [hl,(IsLocallyConstant.iff_eventually_eq _).mp (orbit_lc v) 1]
        with σ he hv
      change (d σ)⁻¹ * σ v = v
      rw [he,hd1,inv_one,one_mul,hv]; rfl }
  obtain ⟨z,hz,hz0⟩ := A.fixed LinearMap.id 1 (by exact one_ne_zero)
  refine ⟨z,hz0,fun σ => ?_⟩
  have hsz : (d σ)⁻¹ * σ z = z := hz σ
  rw [← div_eq_inv_mul, div_eq_iff (hd σ)] at hsz
  exact hsz

def lift (c : G → GroupK) (σ : G) := Orbit.G.repr (c σ)

lemma all_ne_zero {F : Type} [Field F] {d : Fin 4 → F} (hd : ∏ i, d i = 1) (i : Fin 4) :
    d i ≠ 0 := by
  have h : IsUnit (∏ i, d i) := by rw [hd]; exact isUnit_one
  exact (IsUnit.prod_univ_iff.mp h i).ne_zero

variable {c : G → GroupK}

theorem lifted_factor (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ)) (σ τ : G) :
    ∃ d : Fin 4 → K, ∏ i, d i = 1 ∧
      ∀ i, (lift c σ).val i * (auto σ).mapMatrix ((lift c τ).val i) =
        d i • (lift c (σ*τ)).val i := by
  have he : project (lift c σ * G'.map (auto σ) (lift c τ)) = project (lift c (σ*τ)) := by
    rw [map_mul,← Orbit.G.map_project]
    simp only [lift, Orbit.G.project_repr, hm]
    rfl
  exact (project_eq _ _).mp he

def slotOf (lc : IsLocallyConstant c) (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    (i : Fin 4) : Slot where
  c := fun σ => (lift c σ).val i
  reg := fun σ => (lift c σ).isUnit_det i
  locally := lc.comp (fun g => (Orbit.G.repr g).val i)
  factor := fun σ τ => by
    obtain ⟨d,hd,he⟩ := lifted_factor hm σ τ
    exact ⟨d i,all_ne_zero hd i,he i⟩

theorem splits_of_local (lc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ)) (i : Fin 4)
    {F : Type} [Field F] [CharZero F] (h : LocalTrivial c F) :
    (slotOf lc hm i).Splits F := by
  obtain ⟨u,hu⟩ := h
  let U := Orbit.G.repr u
  refine ⟨U.val i,U.isUnit_det i,fun τ => ?_⟩
  have he : project (U * G'.map (Slot.inc F) (lift c (restrict F τ))) =
      project (G'.map (Slot.loc τ) U) := by
    rw [map_mul,← Orbit.G.map_project,← Orbit.G.map_project]
    simp only [U,lift,Orbit.G.project_repr]
    rw [Slot.inc,hu,mul_inv_cancel_left]
    rfl
  obtain ⟨d,hd,he⟩ := (project_eq _ _).mp he
  exact ⟨d i,all_ne_zero hd i,he i⟩


theorem four_slots (lc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    (real : LocalTrivial c ℝ)
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, LocalTrivial c ℚ_[p]) :
    ∃ (U : Fin 4 → M₂ K) (d : G → Fin 4 → K),
      (∀ i, IsUnit (U i).det) ∧ (∀ σ i, d σ i ≠ 0) ∧
      ∀ σ i, U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (U i) := by
  have hs (i : Fin 4) := (slotOf lc hm i).split (splits_of_local lc hm i real)
    (fun p hp => splits_of_local lc hm i (padic p hp))
  choose U hU h using hs
  choose d hd he using h
  exact ⟨U,fun σ i => d i σ,hU,fun σ i => hd i σ,fun σ i => he i σ⟩

theorem compose_scalar (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    {U : Fin 4 → M₂ K} {d : G → Fin 4 → K} (hu : ∀ i, IsUnit (U i).det)
    (he : ∀ σ i, U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (U i))
    (σ τ : G) : ∏ i, d (σ*τ) i = (∏ i, d σ i) * σ (∏ i, d τ i) := by
  obtain ⟨e,he₁,he₂⟩ := lifted_factor hm σ τ
  calc
    _ = ∏ i, e i * d (σ*τ) i := by rw [Finset.prod_mul_distrib,he₁,one_mul]
    _ = _ := by
      rw [map_prod,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      let X := (auto (σ*τ)).mapMatrix (U i)
      have hx : X ≠ 0 := by
        intro hz
        have h := congrArg Matrix.det hz
        unfold X at h
        rw [← RingHom.map_det, Matrix.det_zero] at h
        exact ((hu i).map _).ne_zero h
      apply smul_left_injective K hx
      change (e i * d (σ*τ) i) • X = (d σ i * σ (d τ i)) • X
      rw [mul_smul,mul_smul]
      unfold X
      rw [← he,← Matrix.mul_smul,← he₂,← mul_assoc,he,Matrix.smul_mul,← map_mul,
        he,map_smul]
      rfl

theorem scalar_product (lc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    {U : Fin 4 → M₂ K} {d : G → Fin 4 → K} (hu : ∀ i, IsUnit (U i).det)
    (hd : ∀ σ i, d σ i ≠ 0)
    (he : ∀ σ i, U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (U i)) :
    ∃ z : K, z ≠ 0 ∧ ∀ σ : G, σ z = z * ∏ i, d σ i := by
  apply scalar_descent (fun σ => ∏ i, d σ i)
    (fun σ => Finset.prod_ne_zero_iff.mpr fun i _ => hd σ i) (compose_scalar hm hu he)
  have hU : ∀ᶠ σ in 𝓝 1, ∀ i, (auto σ).mapMatrix (U i) = (auto 1).mapMatrix (U i) :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (auto_lc _) _
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc 1,hU] with σ hσ hu'
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hne : U i ≠ 0 := by
    intro hz
    exact (hu i).ne_zero (by rw [hz,Matrix.det_zero])
  apply smul_left_injective K hne
  have h := he σ i
  rw [hu' i,show lift c σ = lift c 1 from congrArg Orbit.G.repr hσ,he 1] at h
  exact h.symm


theorem normalize (lc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * γ ℚ σ (c τ))
    (real : LocalTrivial c ℝ)
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, LocalTrivial c ℚ_[p]) :
    ∃ (U : Fin 4 → M₂ K) (d : G → Fin 4 → K),
      (∀ i, IsUnit (U i).det) ∧ (∀ σ, ∏ i, d σ i = 1) ∧
      ∀ σ i, U i * (lift c σ).val i = d σ i • (auto σ).mapMatrix (U i) := by
  obtain ⟨U,d,hu,hd,he⟩ := four_slots lc hm real padic
  obtain ⟨z,hz,hze⟩ := scalar_product lc hm hu hd he
  let r : Fin 4 → K := ![z,1,1,1]
  have hr : ∏ i, r i = z := by simp [r,Fin.prod_univ_four]
  have hr' (i : Fin 4) : r i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (by rw [hr]; exact hz : ∏ i, r i ≠ 0)) i (Finset.mem_univ _)
  refine ⟨fun i => r i • U i,fun σ i => r i*d σ i / σ (r i),?_,?_,?_⟩
  · intro i
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (hr' i)).pow _).mul (hu i)
  · intro σ
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod,hr,
      ← hze,div_self ((map_ne_zero σ).2 hz)]
  · intro σ i
    rw [Matrix.smul_mul,he,map_smul,← mul_smul,← mul_smul,
      show auto σ (r i) = σ (r i) from rfl, div_mul_cancel₀ _ ((map_ne_zero σ).2 (hr' i))]

end TwoMarked.Obstruction
