import SFRGrid
import QRPart
import Mirror

/-!
# The two twists of the same projected point

The reflected entry in a row or grid can be multiplied by a fixed sign.
For the varying twist take the usual projection. For the other twist
interchange the factors and negate the reflected entry, so the same
point occurs in both projections. Restricting to the kernel of the
twisting character preserves the inertia witnesses at all large primes.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent Descent.TwoProjection Varying
open scoped Classical WeierstrassCurve

open private term sign term_act term_sum term_red restrict_rotation reflected reverse from QRPart

variable {B : ShortCurve} {D d : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {H J : Subgroup GQ} {δ : H →* Multiplicative (ZMod (p+1))}
    {ε : H →* Multiplicative (ZMod (q+1))}

theorem FullRotation.restrict (hf : FullRotation δ) (hi : J ≤ H)
    (hj : ∀ g : GQ, Inr p g → g ∈ J) : FullRotation (δ.comp (Subgroup.inclusion hi)) := by
  intro a
  obtain ⟨u,hu,ha⟩ := hf a
  exact ⟨⟨u,hj u hu⟩,hu,ha⟩

namespace Projection

variable (Y : ClassPoint B D d) (hd : (d : ℚ) ≠ 0) (c : ℤ)
    {s : Fibre B p} {s' : Fibre (B.twist d hd) p}

private theorem sum_multiple (f : ZMod (p+1) → Tate.Points B.model)
    (P : Tate.Points B.model) (hf : ∑ i, f i = fibreTrace s • P) :
    (∑ i, c • f i) = fibreTrace s • (c • P) := by
  rw [← Finset.smul_sum, hf, smul_comm]

private theorem red_multiple {P Q : Tate.Points B.model}
    (hP : ∀ g, s.red (Tate.act B.model g P) = s.F (s.red (Tate.act B.model g Q))) (g : GQ) :
    s.red (Tate.act B.model g (c • P)) = s.F (s.red (Tate.act B.model g (c • Q))) := by
  rw [map_zsmul, map_zsmul, hP, map_zsmul, map_zsmul, map_zsmul]

private def row (p : ℕ) (α : ZMod (p+1) → Tate.Points B.model) :
    ZMod (p+1) → Tate.Points (B.twist d hd).model :=
  fun i ↦ term Y hd (sign Y p) (α i) (c • α (-i))

variable [H.Normal]

private theorem row_at (h : D*d < 0) (hi : J ≤ H) (hj : ∀ u : J, Y.qd.χ u = 1)
    (hk : ∀ X, s.red (Tate.twistEquiv B hd Y.qd X) = 0 ↔ s'.red X = 0)
    (hδ : Rotation H (Y.qD.mul Y.qd).χ p δ)
    {α : ZMod (p+1) → Tate.Points B.model} (ha : RowAt s δ Y.point α) :
    RowAt s' (δ.comp (Subgroup.inclusion hi)) (term Y hd 1 Y.point (c • Y.point))
      (row Y hd c p α) := by
  obtain ⟨hact,hs,hr⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro u i
    let w := Subgroup.inclusion hi u
    unfold row
    rw [term_act Y hd _ _ _ u (hj u), map_zsmul]
    erw [hact w, hact (reflected w), reverse Y h hδ, MonoidHom.comp_apply, neg_add]
  · simpa only [row, mul_one] using term_sum Y hd s' 1 α (fun i ↦ c • α i)
      Y.point (c • Y.point) hs (sum_multiple c α _ hs)
  · intro g i
    simpa only [row, mul_one] using term_red Y hd hk 1 (fun σ ↦ hr σ i)
      (red_multiple c (fun σ ↦ hr σ (-i))) g

private theorem grid_at (h : D*d < 0) (hi : J ≤ H) (hj : ∀ u : J, Y.qd.χ u = 1)
    {t : Fibre B q} {t' : Fibre (B.twist d hd) q}
    (hk : ∀ X, t.red (Tate.twistEquiv B hd Y.qd X) = 0 ↔ t'.red X = 0)
    (hδ : Rotation H (Y.qD.mul Y.qd).χ p δ)
    (hε : Rotation H (Y.qD.mul Y.qd).χ q ε)
    {α : ZMod (p+1) → Tate.Points B.model} (ha : GridAt s t δ ε Y.point α)
    (s' : Fibre (B.twist d hd) p) :
    GridAt s' t' (δ.comp (Subgroup.inclusion hi)) (ε.comp (Subgroup.inclusion hi))
      (term Y hd 1 Y.point (c • Y.point)) (row Y hd c p α) := by
  obtain ⟨γ,β,hγ,hact,hp,hq,hr⟩ := ha
  refine ⟨row Y hd c q γ, fun i j ↦
    term Y hd (sign Y q * sign Y p) (β i j) (c • β (-i) (-j)),
    row_at Y hd c h hi hj hk hε hγ, ?_, ?_, ?_, ?_⟩
  · intro u i j
    let w := Subgroup.inclusion hi u
    dsimp only
    rw [term_act Y hd _ _ _ u (hj u), map_zsmul]
    erw [hact w, hact (reflected w), reverse Y h hδ, reverse Y h hε, neg_add, neg_add]
    rfl
  · intro j
    rw [mul_comm (sign Y q)]
    exact term_sum Y hd s' (sign Y q) (fun i ↦ β i j) (fun i ↦ c • β i (-j)) _ _
      (hp j) (sum_multiple c (fun i ↦ β i (-j)) _ (hp (-j)))
  · intro i
    exact term_sum Y hd t' (sign Y p) (β i) (fun j ↦ c • β (-i) j) _ _
      (hq i) (sum_multiple c (β (-i)) _ (hq (-i)))
  · intro g i j
    exact term_red Y hd hk (sign Y p) (fun σ ↦ hr σ i j)
      (red_multiple c (fun σ ↦ hr σ (-i) (-j))) g

private theorem layers (h : D*d < 0) (hr : RamifiedRows B Y.point (Y.qD.mul Y.qd).χ) :
    RamifiedLayers (B.twist d hd) (term Y hd 1 Y.point (c • Y.point)) (Y.qD.mul Y.qd).χ := by
  obtain ⟨H, hnormal, hopen, hχ, N, hN⟩ := hr
  let J := H ⊓ Y.qd.χ.ker
  have hi : J ≤ H := inf_le_left
  have hj (u : J) : Y.qd.χ u = 1 := u.property.2
  have hker : IsOpen (Y.qd.χ.ker : Set GQ) :=
    Y.qd.continuous.isOpen_preimage {1} (isOpen_discrete _)
  have ho : IsOpen (J : Set GQ) := hopen.inter hker
  obtain ⟨M,hM⟩ := twist_fibres_inr_away B d hd Y.qd
  obtain ⟨A,hA⟩ := eventually_inr_mem J ho
  refine ⟨J,inferInstance,ho,fun u ↦ hχ (Subgroup.inclusion hi u),N + M + A,?_⟩
  intro p hp _ hpχ
  obtain ⟨s,s',hs,hk⟩ := hM p (by omega)
  obtain ⟨δ,hf,hδ,α,hα,L,hL⟩ := hN p (by omega) hpχ s
  refine ⟨s',hs,_,hf.restrict hi (hA p (by omega)),restrict_rotation hδ hi,
    row Y hd c p α,row_at Y hd c h hi hj hk hδ hα,L + M + A,?_⟩
  intro q hq _ hqχ
  obtain ⟨t,t',ht,hk'⟩ := hM q (by omega)
  obtain ⟨ε,hg,hε,hβ⟩ := hL q (by omega) hqχ t
  exact ⟨t',ht,_,hg.restrict hi (hA q (by omega)),restrict_rotation hε hi,
    grid_at Y hd c h hi hj hk' hδ hε hβ s'⟩

end Projection

/-- The centre descends to a rational point on the varying twist. -/
theorem ramified_layers_of_part (Y : ClassPoint B D d) (h : D*d < 0) (hd : (d : ℚ) ≠ 0)
    (hr : RamifiedRows B Y.point (Y.qD.mul Y.qd).χ) :
    RamifiedLayers (B.twist d hd) ((Tate.twistEquiv B hd Y.qd).symm (part Y))
      (Y.qD.mul Y.qd).χ := by
  simpa only [term, one_zsmul, part] using Projection.layers Y hd 1 h hr

/-- On the opposite twist the same centre transforms by the imaginary
quadratic character, as in `Descent.part_twist_eigen`. -/
theorem ramified_layers_of_anti (Y : ClassPoint B D d) (h : D*d < 0) (hD : (D : ℚ) ≠ 0)
    (hr : RamifiedRows B Y.point (Y.qD.mul Y.qd).χ) :
    RamifiedLayers (B.twist D hD) ((Tate.twistEquiv B hD Y.qD).symm (part Y))
      (Y.qD.mul Y.qd).χ := by
  have hc := Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  rw [MonoidHom.mul_apply] at hc
  have he : Y.qd.χ cc = -Y.qD.χ cc := by
    rcases Int.units_eq_one_or (Y.qD.χ cc) with hv | hv <;> simpa [hv] using hc
  have hm : ((mirror Y).qD.mul (mirror Y).qd).χ = (Y.qD.mul Y.qd).χ := by
    rw [mirror_qD, mirror_qd, QuadraticAction.mul_χ, QuadraticAction.mul_χ, mul_comm]
  have hr' : RamifiedRows B (mirror Y).point ((mirror Y).qD.mul (mirror Y).qd).χ := by
    rwa [hm, mirror_point]
  have H := Projection.layers (mirror Y) hD (-1) (by rwa [mul_comm]) hr'
  rw [hm] at H
  simpa only [term, mirror_point, mirror_qD, mirror_qd, he, Units.val_neg, one_zsmul,
    neg_one_smul, map_neg, neg_smul, smul_neg, neg_neg, part] using H

#print axioms FullRotation.restrict
#print axioms ramified_layers_of_part
#print axioms ramified_layers_of_anti

end PrimeTwists.ShaProof
