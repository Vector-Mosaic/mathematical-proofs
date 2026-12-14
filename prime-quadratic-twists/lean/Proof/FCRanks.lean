import SPair
import FCFricke
import ECClassical
import KDSeed

/-!
# Simultaneous arithmetic and analytic rank

Use the very same genus sum in both calculations. Its derivative
detects the analytic order, while reflection and descent compute the
Mordell–Weil rank. No external assertion on ranks is used.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic Elliptic.Specialize Canonical ComplexAdic
open scoped Classical WeierstrassCurve ENat

/-- Local arithmetic and analytic ranks for a fixed representative.
Keep the root function explicit to compare the two twisting signs. -/
theorem ranks_pattern (hnf : NewformInput embedding) {w : ShortCurve → ℤˣ}
    (hw : ClassicalModularity conductor w) (hz : Specialize.GrossZagier)
    (E : ShortCurve) {M : ℕ} {a : ℤ} (hM : M ≠ 0) (h8 : 8 ∣ M)
    (hN : (conductor E).primeFactors ⊆ M.primeFactors) (ha : IsCoprime a (M : ℤ)) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → m.Coprime M →
        localClass M.primeFactors a m → w (E.twist m hm) = w₀) ∧
      ChebotarevClass (fun p => p.Coprime M ∧ localClass M.primeFactors a p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w (E.primeTwist p hp) : ℤ) : ℕ∞) ∧
          (E.primeTwist p hp).rank = (minimumRank (w (E.primeTwist p hp) : ℤ) : Cardinal) ∧
          Finite (E.primeTwist p hp).model.sha) := by
  choose Q hQ using hz
  let X : Images := fun E => (Q E).images
  obtain ⟨cm,hg⟩ := images_for Q hQ
  let b := artin cm.cm.split
  have split := Moment.split_twist hw.modular
  have reduction : ReductionInput conductor (collection X) :=
    reduction_of_geometry b (geometry cm.cm.reduction)
  have height : Rankin.HeightFormula conductor (collection X) :=
    height (height_of_derivative b hg)
  obtain ⟨L, hL, hFE⟩ := hw.modular.exists_L
  have hneg : (conductor E.negTwist).primeFactors ⊆ M.primeFactors := by
    intro p hp
    rcases E.negTwist_support hp with rfl | hp'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 8) h8,hM⟩
    · exact hN hp'
  obtain ⟨P⟩ := PairedFamily.exists hL hFE (hw.modular.rootRule (fun _ => rfl))
    (split.split hw.modular (fun _ => rfl) L hL) E hM h8 hN hneg ha
  refine ⟨w (E.twist P.m₀ P.m₀_ne),fun m hm => P.constant_sign hm,?_⟩
  have hc := reduction.geometric
  have gz := height.grossZagier hw (fun _ => rfl) L hL
  obtain ⟨Y,hY⟩ := hc.seed _ _ _ P.seed_pair
  have ht := (P.criterion gz P.m₀_ne P.seed_pair Y hY).mpr P.seed_derivative
  apply (P.prime_points hnf hc Y hY ht).mono
  rintro p hp ⟨hc,hl,h,Y,hY,hy⟩
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hA := (P.factor hp' hp.squarefree hc hl).mp ((P.criterion gz hp' h Y hY).mp hy)
  have hB := pair_ordinal hw Q (fun C => reflect hw (Q C)) P.B h Y hY hy (P.d_ne hp')
  have hD : (P.D : ℚ) ≠ 0 := by exact_mod_cast h.fixed.ne_zero
  have hs := (ShaProof.finite_collection (Q P.B) (fun _ _ _ _ => rfl) h Y hY hy hD (P.d_ne hp')).2
  rw [P.twist_eq hp'] at hB hs
  exact ⟨hc,hl,hp,L (E.primeTwist p hp),hL _,hA,hB,hs⟩

theorem ranks_at_units (hnf : NewformInput embedding) (modular : PrimeModularity)
    (hz : Specialize.GrossZagier)
    (E : ShortCurve) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w₀ : ℤ) : ℕ∞) ∧
          (E.primeTwist p hp).rank = (minimumRank (w₀ : ℤ) : Cardinal) ∧
          Finite (E.primeTwist p hp).model.sha) := by
  obtain ⟨w,hw⟩ := (modularity modular).signs
  obtain ⟨u, hu, hunit⟩ := Seed.exists_padic_representatives S h2 hS v
  obtain ⟨M, a, hM, h8, he, ha, hclass⟩ := Seed.exact_class S h2 hS u hu
  obtain ⟨w₀,h₀,h⟩ := ranks_pattern hnf hw hz E hM h8 (he.symm ▸ hN) ha
  refine ⟨w₀, ?_, ?_⟩
  · intro m hm hs hv
    obtain ⟨hc,hl⟩ := (hclass m).mp ((hunit m).mpr hv)
    exact (hw.root_iff _ _).mpr (h₀ m hm hs hc hl)
  · apply h.mono
    rintro p hp ⟨hc,hl,hp',f,hf,ha,hb,hsf⟩
    have hs : w (E.primeTwist p hp') = w₀ := h₀ _ _ hp.squarefree hc hl
    rw [hs] at ha hb
    exact ⟨(hunit p).mp ((hclass p).mpr ⟨hc,hl⟩),hp',f,hf,ha,hb,hsf⟩

/-- Use both twisting signs with the same original root number. The twists
obtained from the positive local squares keep the sign, while the negative
ones chosen at the second level reverse it. -/
theorem opposite_classes (hnf : NewformInput embedding) (modular : PrimeModularity)
    (hz : Specialize.GrossZagier) (E : ShortCurve) :
    ∃ s : ℤˣ, HasRootNumber E (conductor E) s ∧
      (ChebotarevClass fun p => ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (s : ℤ))) ∧
      (ChebotarevClass fun p => ∃ hp : p.Prime,
        Ranks (E.negPrimeTwist p hp) (minimumRank (-(s : ℤ)))) := by
  obtain ⟨w,hw⟩ := (modularity modular).signs
  let M := 8 * conductor E * conductor E.negTwist
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (conductor_ne E)) (conductor_ne _)
  have h8 : 8 ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hN := Nat.primeFactors_mono
    (dvd_mul_of_dvd_left (dvd_mul_left (conductor E) 8) (conductor E.negTwist)) hM
  have hneg := Nat.primeFactors_mono (dvd_mul_left (conductor E.negTwist) (8 * conductor E)) hM
  have hr := (hw.modular.rootRule (fun _ => rfl) E).restrict
  have class_rank (F : ShortCurve) (h : (conductor F).primeFactors ⊆ M.primeFactors)
      (a : ℤ) (ha : IsCoprime a (M : ℤ)) :
      ChebotarevClass (fun p => localClass M.primeFactors a p ∧
        ∃ hp : p.Prime, Ranks (F.primeTwist p hp) (minimumRank (w (F.primeTwist p hp) : ℤ))) := by
    obtain ⟨_,_,hx⟩ := ranks_pattern hnf hw hz F hM h8 h ha
    apply hx.mono
    rintro p _ ⟨_,hl,hp,f,hf,h₁,h₂,hsf⟩
    exact ⟨hl,hp,⟨f,hf,h₁⟩,h₂,hsf⟩
  have h₁ : ChebotarevClass (fun p => ∃ hp : p.Prime,
      Ranks (E.primeTwist p hp) (minimumRank (w E : ℤ))) := by
    apply (class_rank E hN 1 ⟨1,0,by simp⟩).mono
    rintro p hp ⟨hl,hp',hra⟩
    rw [hr.positive hN p hp hl] at hra
    exact ⟨hp',hra⟩
  have h₂ : ChebotarevClass (fun p => ∃ hp : p.Prime,
      Ranks (E.negPrimeTwist p hp) (minimumRank (-(w E : ℤ)))) := by
    apply (class_rank E.negTwist hneg (-1) ⟨-1,0,by simp⟩).mono
    rintro p hp ⟨hl,hp',hra⟩
    rw [hr.negative hN p hp hl, E.negTwist_primeTwist] at hra
    exact ⟨hp',hra⟩
  exact ⟨w E, (hw.root_iff _ _).mpr rfl, h₁, h₂⟩

#print axioms opposite_classes

theorem signed_classes (hnf : NewformInput embedding) (modular : PrimeModularity)
    (hz : Specialize.GrossZagier)
    (E : ShortCurve) : SignedClasses E := by
  obtain ⟨s,_,h₁,h₂⟩ := opposite_classes hnf modular hz E
  intro j hj
  rcases Int.units_eq_one_or s with he | he <;>
    interval_cases j <;> simp only [he,Units.val_neg,Units.val_one,minimumRank] at h₁ h₂ <;>
    norm_num at h₁ h₂ <;> first | exact .inl h₁ | exact .inr h₂

#print axioms ranks_pattern
#print axioms ranks_at_units
#print axioms signed_classes
end PrimeTwists.ModularMap
