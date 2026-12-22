import RepulsionGrowth
import KernelRankHeight

/-! # Counting an arbitrary subset of the partition

A class contains at most one torsion point. Every other point gives a unit
vector. The counting lemma works both for the full sphere and for one cap
with fixed axis. -/

noncomputable section
open scoped RealInnerProductSpace
namespace TwoMarked.Repulsion
open Component Packing

variable {A B : ℤ} [(curve A B).IsElliptic]

/-- A bound for all finite spherical codes in a prescribed region. -/
def CodeBound (Ω : HeightSpace (curve A B) → Prop) (R : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → HeightSpace (curve A B)),
    (∀ i, ‖x i‖ = 1) → (∀ i, Ω (x i)) →
    (∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ 1/2) → (Fintype.card ι : ℝ) ≤ R

private lemma one_class {ι : Type} [Fintype ι] (P : ι → Points A B)
    (h : ∀ i j, i ≠ j → Gap (P i) (P j))
    {Ω : HeightSpace (curve A B) → Prop} (hΩ : ∀ i, Ω (heightDirection (curve A B) (P i)))
    {R : ℝ} (hR : CodeBound Ω R) : (Fintype.card ι : ℝ) ≤ R + 1 := by
  classical
  let tor := fun i => IsOfFinAddOrder (P i)
  have hsmall : Fintype.card {i // tor i} ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro i j
    apply Subtype.ext
    by_contra hne
    have ht : IsOfFinAddOrder (P i.val - P j.val) := by
      rw [sub_eq_add_neg]
      exact IsOfFinAddOrder.add i.property (IsOfFinAddOrder.neg j.property)
    exact (h i.val j.val hne).1.ne'
      ((P i.val - P j.val).canonicalHeight_eq_zero_iff_isOfFinAddOrder.mpr ht)
  have hrest := hR (fun i : {i // ¬tor i} => heightDirection (curve A B) (P i.val))
    (fun i => heightDirection_unit _ i.property)
    (fun i => hΩ i.val)
    (fun i j hne => heightDirection_separated _ i.property j.property
      (h i.val j.val (fun he => hne (Subtype.ext he))).2)
  have hcard := Fintype.card_subtype_compl tor
  have hle : Fintype.card ι ≤ Fintype.card {i // ¬tor i} + 1 := by omega
  exact le_trans (by exact_mod_cast hle : (Fintype.card ι : ℝ) ≤
      (Fintype.card {i // ¬tor i} : ℝ) + 1) (add_le_add_left hrest _)

private lemma all_classes {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → Points A B) (c : ι → κ)
    (h : ∀ i j, i ≠ j → c i = c j → Gap (P i) (P j))
    {Ω : HeightSpace (curve A B) → Prop} (hΩ : ∀ i, Ω (heightDirection (curve A B) (P i)))
    {R : ℝ} (hR : CodeBound Ω R) :
    (Fintype.card ι : ℝ) ≤ (Fintype.card κ : ℝ) * (R + 1) := by
  classical
  have hk (k : κ) : (Fintype.card {i // c i = k} : ℝ) ≤ R+1 :=
    one_class (fun i : {i // c i = k} => P i.val)
      (fun i j hne => h i.val j.val (fun he => hne (Subtype.ext he))
        (i.property.trans j.property.symm)) (fun i => hΩ i.val) hR
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv c),Fintype.card_sigma,Nat.cast_sum]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hk k)).trans_eq
    (by simp; ring)

abbrev rank (A B : ℤ) := Module.finrank ℤ (curve A B).toAffine.Point

/-- Apply either spherical code bound at scale H. -/
theorem count_region {N : ℕ} {H C D α : ℝ}
    (hh : 1 ≤ H) (ha : |(A:ℝ)| ≤ H^4) (hb : |(B:ℝ)| ≤ H^6) (hd : (short A B).Δ ≠ 0)
    (hn : H ≤ 2^N) (hC : (Fintype.card (Color (short A B).Δ.natAbs N) : ℝ) ≤ C)
    (hD : 0 < D) (hα : 0 ≤ α) {Ω : HeightSpace (curve A B) → Prop}
    (hcode : CodeBound Ω (D * Real.exp ((α * Real.log 2) *
      Module.finrank ℝ (HeightSpace (curve A B)))))
    (s : Finset Pair)
    (hs : ∀ z ∈ s, OnCurve A B z ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3 ∧
      Ω (heightDirection (curve A B) (point A B z))) :
    (s.card:ℝ) ≤ C * (D + 1) * ((2:ℝ)^rank A B)^α := by
  have hp := zero_le_one.trans hh
  obtain ⟨c,hc⟩ := partition hd (ha.trans (pow_le_pow_left₀ hp hn _))
    (hb.trans (pow_le_pow_left₀ hp hn _)) (s:=s) (fun z h => ⟨(hs z h).1,
      (hs z h).2.1.trans (pow_le_pow_left₀ hp hn _),
      (hs z h).2.2.1.trans (pow_le_pow_left₀ hp hn _)⟩)
  have hcnt := all_classes (fun z : ↥s => point A B z.val) c hc
    (fun z => (hs z.val z.property).2.2.2) hcode
  have hR : Real.exp (α * Real.log 2 * (Module.finrank ℝ (HeightSpace (curve A B)):ℝ)) =
      ((2:ℝ)^rank A B)^α := by
    rw [heightSpace_finrank,Real.rpow_def_of_pos (by positivity),Real.log_pow]
    unfold rank
    congr 1
    ring
  rw [Fintype.card_coe,hR] at hcnt
  let L := ((2:ℝ)^rank A B)^α
  have hL : 1 ≤ L := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hα
  have hC₀ := (Nat.cast_nonneg _).trans hC
  apply hcnt.trans
  calc
    _ ≤ C * (D*L+1) := mul_le_mul_of_nonneg_right hC (by unfold L; positivity)
    _ ≤ C * (D*L+L) := mul_le_mul_of_nonneg_left (add_le_add_right hL _) hC₀
    _ = _ := by unfold L; ring

end TwoMarked.Repulsion
