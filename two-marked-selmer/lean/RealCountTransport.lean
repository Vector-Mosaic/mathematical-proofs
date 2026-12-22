import RealCountQuartic
import RealCountWeight

/-! # Finite lists of integral transporters around a regular tensor -/
open Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace TwoMarked.RealCount

open QuarticGap Orbit

lemma compact_coefficients (K : Set (Mat ℝ)) (hK : IsCompact K) (i : Fin 4) :
    ∃ C : ℝ, ∀ x ∈ K, CoeffBound (quarticOf x i) C := by
  have h := continuous_quarticOf i
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn h.a.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn h.b.continuousOn
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn h.c.continuousOn
  obtain ⟨d,hd⟩ := hK.exists_bound_of_continuousOn h.d.continuousOn
  obtain ⟨e,he⟩ := hK.exists_bound_of_continuousOn h.e.continuousOn
  refine ⟨max a (max b (max c (max d e))),fun x hx => ?_⟩
  exact ⟨le_max_of_le_left (ha x hx),le_max_of_le_right (le_max_of_le_left (hb x hx)),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hc x hx))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hd x hx)))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (he x hx))))⟩

abbrev Lifts := Fin 4 → Orbit.Small ℤ

def realLift (M : Lifts) (i : Fin 4) : Orbit.Small ℝ := (M i).map Int.cast

abbrev Slot := Fin 4 × Fin 2 × Fin 2

def entries (M : Lifts) (t : Slot) : ℤ := M t.1 t.2.1 t.2.2

lemma entries_inj : Function.Injective entries := by
  intro M N h
  funext i
  ext r c
  exact congrFun h (i,r,c)

lemma finite_entries (U : Fin 4 → ℝ) :
    {M : Lifts | ∀ i r c, ‖realLift M i r c‖ ≤ U i}.Finite := by
  let T (t : Slot) := Set.Icc ⌈-U t.1⌉ ⌊U t.1⌋
  have hfin : (Set.univ.pi T).Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage entries_inj.injOn).subset ?_
  intro M hM t _
  have h := hM t.1 t.2.1 t.2.2
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨Int.ceil_le.mpr h.1, Int.le_floor.mpr h.2⟩

lemma entry_upper {f g : Q ℝ} {m : Orbit.Small ℝ} {C δ : ℝ}
    (hf : CoeffBound f C) (hg : CoeffBound g C)
    (h : Transforms m f g) (hd : ‖m.det‖ = 1)
    (hδ : 0 < δ) (hl : δ < ‖disc f‖) (r c : Fin 2) :
    ‖m r c‖ ≤ max 1 ((10:ℝ)^12 * C^6 / δ) := by
  have hn : m.det ≠ 0 := norm_pos_iff.mp (hd.symm ▸ zero_lt_one)
  have he := entry_bound h hn hf hg r c
  rw [hd, one_pow, mul_one] at he
  rcases le_total ‖m r c‖ 1 with hsmall | hbig
  · exact le_max_of_le_left hsmall
  · apply le_max_of_le_right
    rw [le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul hl.le (le_self_pow₀ hbig (by decide)) (norm_nonneg _)
      (norm_nonneg _)).trans he

lemma stable_disc {X : Type} [TopologicalSpace X] {x : X} (f : X → Q ℝ)
    (hf : ContinuousQ f) (h : disc (f x) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, δ < ‖disc (f y)‖ := by
  have hp := norm_pos_iff.mpr h
  refine ⟨_, half_pos hp, continuousAt_const.eventually_lt hf.disc.norm.continuousAt ?_⟩
  exact half_lt_self hp

theorem finite_transporters_aux {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    (F : X → Fin 4 → Q ℝ) (T : Lifts → X → X)
    (continuousF : ∀ i, ContinuousQ (fun x => F x i))
    (boundedF : ∀ (K : Set X), IsCompact K → ∀ i, ∃ C : ℝ, ∀ x ∈ K, CoeffBound (F x i) C)
    (hcov : ∀ M Y, factor (realLift M) = 1 → ∀ i,
       Transforms (realLift M i) (F Y i) (F (T M Y) i))
    (B : X) (L : ℝ)
    (hreg : ∀ i, disc (F B i) ≠ 0) :
    ∃ W : Set Lifts, W.Finite ∧
      ∀ᶠ Y in 𝓝 B, ∀ M : Lifts, factor (realLift M) = 1 →
      (∀ i, ‖(realLift M i).det‖ = 1) → ‖T M Y‖ ≤ L → M ∈ W := by
  let R := max L (‖B‖ + 1)
  have hnear : ∀ᶠ Y in 𝓝 B, ‖Y‖ < R := by
    apply (continuous_norm.continuousAt).eventually_lt continuousAt_const
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let K := Metric.closedBall (0 : X) R
  have hk : IsCompact K := isCompact_closedBall _ _
  choose C hC using boundedF K hk
  choose δ hp hδ using fun i => stable_disc _ (continuousF i) (hreg i)
  let U (i : Fin 4) := max 1 ((10:ℝ)^12 * (C i)^6 / δ i)
  refine ⟨_, finite_entries U, ?_⟩
  filter_upwards [hnear,eventually_all.mpr hδ] with Y hY hdisc
  intro M hf hd hM i r c
  have hmem : Y ∈ K := by simpa [K, Metric.mem_closedBall] using hY.le
  have htarget : T M Y ∈ K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hM.trans (le_max_left _ _)
  exact entry_upper (hC i Y hmem) (hC i _ htarget)
    (hcov _ _ hf i) (hd i) (hp i) (hdisc i) r c

/-- A single finite list suffices in a neighborhood of any regular real tensor.
The real box can contain singular tensors. The source has nonzero discriminants. -/
theorem finite_transporters (B : Mat ℝ) (L : ℝ)
    (hreg : ∀ i, disc (quarticOf B i) ≠ 0) :
    ∃ T : Set Lifts, T.Finite ∧
      ∀ᶠ Y in 𝓝 B, ∀ M : Lifts, factor (realLift M) = 1 →
      (∀ i, ‖(realLift M i).det‖ = 1) → ‖transform (realLift M) Y‖ ≤ L → M ∈ T := by
  exact finite_transporters_aux quarticOf (fun M => transform (realLift M))
    continuous_quarticOf compact_coefficients (fun M Y hf i => transforms_quarticOf _ Y hf i)
    B L hreg

/-- Passing to the effective integral group permits an arbitrary injective
choice of integral lifts. No multiplicativity of the choice is used. -/
theorem transportFinite_of_regular
    {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (A : Set X) (x : X) (B : X → Mat ℝ) (hB : ContinuousAt B x)
    (M : Γ → Lifts) (hinj : Function.Injective M)
    (hact : ∀ g y, B (g • y) = transform (realLift (M g)) (B y))
    (hf : ∀ g, factor (realLift (M g)) = 1)
    (hd : ∀ g i, ‖(realLift (M g) i).det‖ = 1)
    (hreg : ∀ i, disc (quarticOf (B x) i) ≠ 0)
    (L : ℝ) (hbox : ∀ y ∈ A, ‖B y‖ ≤ L) :
    transportFinite Γ A x := by
  obtain ⟨T,hT,h⟩ := finite_transporters (B x) L hreg
  let S := hT.preimage hinj.injOn
  refine ⟨S.toFinset,?_⟩
  filter_upwards [hB.eventually h] with y hy
  intro g hg
  exact S.mem_toFinset.mpr (hy (M g) (hf g) (hd g) (by rw [← hact]; exact hbox _ hg))

end TwoMarked.RealCount





