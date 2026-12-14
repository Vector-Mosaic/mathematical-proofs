import Mathlib

/-!
# Transfer of locally constant crossed homomorphisms

For a coset t with representative s(t), write x s(t) = s(x t) u(x,t).
The summand for t is the translate of f(u(x,t)) by s(x t). Its two
arguments vary continuously and locally constantly, respectively, so
the transfer needs no continuity hypothesis on the coefficient action.
-/

noncomputable section
namespace PrimeTwists.Descent

variable {G E : Type*} [Group G] [AddCommGroup E]
variable (H : Subgroup G) [H.Normal]

/-- Conjugation on H by the inverse of the chosen representative. -/
def transferConj (t : G ⧸ H) (h : H) : H :=
  ⟨t.out⁻¹ * (h : G) * t.out, (inferInstance : H.Normal).conj_mem' _ h.property _⟩

@[simp] theorem coe_transferConj (t : G ⧸ H) (h : H) :
    (transferConj H t h : G) = t.out⁻¹ * (h : G) * t.out := rfl

private def step (x : G) (t : G ⧸ H) : H :=
  ⟨((x : G ⧸ H) * t).out⁻¹ * x * t.out, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.out_eq', QuotientGroup.out_eq', mul_assoc,
      inv_mul_cancel]⟩

private theorem step_mul (x y : G) (t : G ⧸ H) :
    step H (x * y) t = step H x ((y : G ⧸ H) * t) * step H y t := by
  ext
  simp only [step, Subgroup.coe_mul, QuotientGroup.mk_mul, mul_assoc, mul_inv_cancel_left]

private theorem step_mem (h : H) (t : G ⧸ H) :
    step H h t = transferConj H t h := by
  ext
  simp only [step, coe_transferConj, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]

variable (ρ : G →* Multiplicative (AddAut E)) (f : H → E)

private def term (x : G) (t : G ⧸ H) : E :=
  (ρ ((x : G ⧸ H) * t).out).toAdd (f (step H x t))

private theorem translate_step (x : G) (t : G ⧸ H) (v : E) :
    (ρ ((x : G ⧸ H) * t).out).toAdd ((ρ (step H x t : G)).toAdd v) =
      (ρ x).toAdd ((ρ t.out).toAdd v) := by
  have comp (g h : G) : (ρ g).toAdd ((ρ h).toAdd v) = (ρ (g * h)).toAdd v := by
    rw [map_mul]
    rfl
  rw [comp, comp]
  simp only [step, mul_assoc, mul_inv_cancel_left]

private theorem term_mul (hf : ∀ x y : H, f (x * y) = f x + (ρ (x : G)).toAdd (f y))
    (x y : G) (t : G ⧸ H) :
    term H ρ f (x * y) t =
      term H ρ f x ((y : G ⧸ H) * t) + (ρ x).toAdd (term H ρ f y t) := by
  unfold term
  rw [step_mul, hf, map_add, QuotientGroup.mk_mul, mul_assoc, translate_step]

private theorem term_smul (m : ℕ) (β : E)
    (hm : ∀ x : H, m • f x = (ρ (x : G)).toAdd β - β) (x : G) (t : G ⧸ H) :
    m • term H ρ f x t =
      (ρ x).toAdd ((ρ t.out).toAdd β) - (ρ ((x : G ⧸ H) * t).out).toAdd β := by
  rw [term, ← map_nsmul, hm, map_sub, translate_step]

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem term_lc (ho : IsOpen (H : Set G)) (hl : IsLocallyConstant f) (t : G ⧸ H) :
    IsLocallyConstant (fun x => term H ρ f x t) := by
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  have hc : Continuous (fun x : G => (x : G ⧸ H) * t) :=
    (QuotientGroup.continuous_mk (N := H)).mul_const t
  have hr : Continuous (fun x : G => ((x : G ⧸ H) * t).out) :=
    continuous_of_discreteTopology.comp hc
  have hs : Continuous (fun x : G => step H x t) :=
    ((hr.inv.mul continuous_id).mul continuous_const).subtype_mk _
  exact ((IsLocallyConstant.iff_continuous _).mpr hc).comp₂
    (hl.comp_continuous hs) (fun t v => (ρ t.out).toAdd v)

/-- Explicit transfer, including its formula on the subgroup and the
coboundary obtained after multiplication by m. -/
theorem transfer_cocycle_explicit [Fintype (G ⧸ H)] (ho : IsOpen (H : Set G))
    (ρ : G →* Multiplicative (AddAut E)) (f : H → E) (hl : IsLocallyConstant f)
    (hf : ∀ x y : H, f (x * y) = f x + (ρ (x : G)).toAdd (f y))
    (m : ℕ) (β : E) (hm : ∀ x : H, m • f x = (ρ (x : G)).toAdd β - β) :
    ∃ F : G → E, IsLocallyConstant F ∧
      (∀ x y : G, F (x * y) = F x + (ρ x).toAdd (F y)) ∧
      (∀ x : G, m • F x = (ρ x).toAdd (∑ t : G ⧸ H, (ρ t.out).toAdd β) -
        ∑ t : G ⧸ H, (ρ t.out).toAdd β) ∧
      ∀ h : H, F h = ∑ t : G ⧸ H, (ρ t.out).toAdd (f (transferConj H t h)) := by
  refine ⟨fun x => ∑ t, term H ρ f x t, ?_, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ht : ∀ᶠ y in nhds x, ∀ t, term H ρ f y t = term H ρ f x t :=
      Filter.eventually_all.mpr fun t => (term_lc H ρ f ho hl t).eventually_eq x
    exact ht.mono fun _ h => Finset.sum_congr rfl fun t _ => h t
  · intro x y
    simp only [term_mul H ρ f hf, Finset.sum_add_distrib, map_sum]
    exact congrArg (· + _) (Equiv.sum_comp (Equiv.mulLeft (y : G ⧸ H)) (term H ρ f x))
  · intro x
    simp only [Finset.smul_sum, term_smul H ρ f m β hm, Finset.sum_sub_distrib, map_sum]
    exact congrArg (_ - ·)
      (Equiv.sum_comp (Equiv.mulLeft (x : G ⧸ H)) (fun t => (ρ t.out).toAdd β))
  · intro h
    apply Finset.sum_congr rfl
    intro t _
    rw [term, step_mem, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]

/-- Transfer with existentially quantified coboundary witness. -/
theorem transfer_cocycle [Fintype (G ⧸ H)] (ho : IsOpen (H : Set G))
    (ρ : G →* Multiplicative (AddAut E)) (f : H → E) (hl : IsLocallyConstant f)
    (hf : ∀ x y : H, f (x * y) = f x + (ρ (x : G)).toAdd (f y))
    (m : ℕ) (β : E) (hm : ∀ x : H, m • f x = (ρ (x : G)).toAdd β - β) :
    ∃ (F : G → E) (B : E), IsLocallyConstant F ∧
      (∀ x y : G, F (x * y) = F x + (ρ x).toAdd (F y)) ∧
      (∀ x : G, m • F x = (ρ x).toAdd B - B) ∧
      ∀ h : H, F h = ∑ t : G ⧸ H, (ρ t.out).toAdd (f (transferConj H t h)) := by
  obtain ⟨F, hF, hc, hm', hr⟩ := transfer_cocycle_explicit H ho ρ f hl hf m β hm
  exact ⟨F, ∑ t : G ⧸ H, (ρ t.out).toAdd β, hF, hc, hm', hr⟩

#print axioms transfer_cocycle_explicit
#print axioms coe_transferConj
#print axioms transfer_cocycle

end PrimeTwists.Descent
