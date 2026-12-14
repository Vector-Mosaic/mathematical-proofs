import QRGrid
import KDPart

/-!
# Projection of two rows and their common grid to the varying twist

Pair the entry at (i,j) with the conjugate entry at (−i,−j).
The projected row carries the sign of the twisting character at its
prime, and the projected grid carries the product of both signs. We
intersect the original subgroup with the kernel of this character once,
before either prime is chosen.
-/

noncomputable section
namespace PrimeTwists.Descent
open Varying
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

namespace TwoProjection

variable (Y : ClassPoint B D d) (hd : (d : ℚ) ≠ 0)

private def sign (p : ℕ) : ℤ := Y.qd.χ (frob p)

private def term (c : ℤ) (P Q : Tate.Points B.model) : Tate.Points (B.twist d hd).model :=
  (Tate.twistEquiv B hd Y.qd).symm
    (c • (P - (Y.qD.χ cc : ℤ) • Tate.act B.model cc Q))

private theorem term_one : term Y hd 1 Y.point Y.point =
    (Tate.twistEquiv B hd Y.qd).symm (part Y) := by
  rw [term, one_zsmul, part]

private theorem term_act (c : ℤ) (P Q : Tate.Points B.model) (u : GQ) (hu : Y.qd.χ u = 1) :
    Tate.act _ u (term Y hd c P Q) =
      term Y hd c (Tate.act B.model u P) (Tate.act B.model (cc⁻¹ * u * cc) Q) := by
  apply (Tate.twistEquiv B hd Y.qd).injective
  unfold term
  rw [Tate.twistEquiv_act, hu, Units.val_one, one_zsmul, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, map_zsmul, map_sub, map_zsmul, ← Tate.act_mul, ← Tate.act_mul,
    ← mul_assoc, mul_inv_cancel_left]

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {s : Fibre B p}
    {s' : Fibre (B.twist d hd) p}

private theorem term_sum (s' : Fibre (B.twist d hd) p) (c : ℤ)
    (f g : ZMod (p+1) → Tate.Points B.model) (P Q : Tate.Points B.model)
    (hf : ∑ i, f i = fibreTrace s • P) (hg : ∑ i, g i = fibreTrace s • Q) :
    (∑ i, term Y hd (sign Y p * c) (f i) (g (-i))) = fibreTrace s' • term Y hd c P Q := by
  have hneg : (∑ i, g (-i)) = ∑ i, g i :=
    Fintype.sum_equiv (Equiv.neg _) _ g fun _ => rfl
  unfold term
  rw [← map_sum, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum,
    hneg, hf, hg, map_zsmul (Tate.act B.model cc), smul_comm (Y.qD.χ cc : ℤ) (fibreTrace s), ← zsmul_sub,
    ← map_zsmul (Tate.twistEquiv B hd Y.qd).symm, fibre_trace_twist B hd Y.qd s s',
    mul_smul, mul_smul,
    smul_comm c (fibreTrace s)]
  rfl

/-- Only equality of the two reduction kernels is needed. The centre
can itself be an entry in the first row, with no eigenvector hypothesis. -/
private theorem term_red
    (hk : ∀ X, s.red (Tate.twistEquiv B hd Y.qd X) = 0 ↔ s'.red X = 0)
    (c : ℤ) {P Q A C : Tate.Points B.model}
    (hP : ∀ g, s.red (Tate.act B.model g P) = s.F (s.red (Tate.act B.model g A)))
    (hQ : ∀ g, s.red (Tate.act B.model g Q) = s.F (s.red (Tate.act B.model g C)))
    (g : GQ) :
    s'.red (Tate.act _ g (term Y hd (sign Y p * c) P Q)) =
      s'.F (s'.red (Tate.act _ g (term Y hd c A C))) := by
  let a : ℤ := Y.qD.χ cc
  have h : s.red (Tate.act B.model g (P - a • Tate.act B.model cc Q)) =
      s.red (Tate.act B.model (frob p) (Tate.act B.model g (A - a • Tate.act B.model cc C))) := by
    rw [← s.equivariant, map_sub, map_zsmul, ← Tate.act_mul, map_sub, map_zsmul, hP, hQ,
      map_sub, map_zsmul, ← Tate.act_mul, map_sub, map_zsmul, map_sub, map_zsmul]
  unfold term
  rw [s'.equivariant, ← sub_eq_zero, ← map_sub, ← hk, map_sub, map_sub, sub_eq_zero,
    Tate.twistEquiv_act, AddEquiv.apply_symm_apply, Tate.twistEquiv_act, Tate.twistEquiv_act,
    AddEquiv.apply_symm_apply]
  simp only [map_zsmul, mul_smul, h, sign, a]
  exact smul_comm _ _ _

variable {H J : Subgroup GQ} [H.Normal]
    {δ : H →* Multiplicative (ZMod (p+1))} {ε : H →* Multiplicative (ZMod (q+1))}

private theorem restrict_rotation [J.Normal] {χ : GQ →* ℤˣ}
    (hδ : Rotation H χ p δ) (hi : J ≤ H) :
    Rotation J χ p (δ.comp (Subgroup.inclusion hi)) := by
  obtain ⟨hc,hconj,hinr,hodd⟩ := hδ
  exact ⟨hc.comp_continuous (Subgroup.continuous_inclusion hi),
    fun t u => hconj t (Subgroup.inclusion hi u),
    fun r _ hr u => hinr r hr (Subgroup.inclusion hi u),
    fun u => hodd (Subgroup.inclusion hi u)⟩

private def reflected (u : H) : H :=
  ⟨cc⁻¹ * u * cc, (inferInstance : H.Normal).conj_mem' _ u.property _⟩

private theorem reverse (h : D*d < 0)
    (hδ : Rotation H (Y.qD.mul Y.qd).χ p δ) (u : H) :
    (δ (reflected u)).toAdd = -(δ u).toAdd := by
  have hc : (Y.qD.mul Y.qd).χ cc = -1 :=
    Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  simpa only [reflected, hc, Units.val_neg, Units.val_one, neg_one_smul] using hδ.2.1 cc u

private def row (p : ℕ) (α : ZMod (p+1) → Tate.Points B.model) :
    ZMod (p+1) → Tate.Points (B.twist d hd).model :=
  fun i ↦ term Y hd (sign Y p) (α i) (α (-i))

private theorem row_at (h : D*d < 0) (hi : J ≤ H) (hj : ∀ u : J, Y.qd.χ u = 1)
    (hk : ∀ X, s.red (Tate.twistEquiv B hd Y.qd X) = 0 ↔ s'.red X = 0)
    (hδ : Rotation H (Y.qD.mul Y.qd).χ p δ)
    {α : ZMod (p+1) → Tate.Points B.model} (ha : RowAt s δ Y.point α) :
    RowAt s' (δ.comp (Subgroup.inclusion hi)) ((Tate.twistEquiv B hd Y.qd).symm (part Y))
      (row Y hd p α) := by
  obtain ⟨hact,hs,hr⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro u i
    let w := Subgroup.inclusion hi u
    unfold row
    rw [term_act Y hd _ _ _ u (hj u)]
    erw [hact w, hact (reflected w), reverse Y h hδ,
      MonoidHom.comp_apply, neg_add]
  · simpa only [row, mul_one, term_one] using
      term_sum Y hd s' 1 α α Y.point Y.point hs hs
  · intro g i
    simpa only [row, mul_one, term_one] using
      term_red Y hd hk 1 (fun σ ↦ hr σ i) (fun σ ↦ hr σ (-i)) g

private theorem grid_at (h : D*d < 0) (hi : J ≤ H) (hj : ∀ u : J, Y.qd.χ u = 1)
    {t : Fibre B q} {t' : Fibre (B.twist d hd) q}
    (hk : ∀ X, t.red (Tate.twistEquiv B hd Y.qd X) = 0 ↔ t'.red X = 0)
    (hδ : Rotation H (Y.qD.mul Y.qd).χ p δ)
    (hε : Rotation H (Y.qD.mul Y.qd).χ q ε)
    {α : ZMod (p+1) → Tate.Points B.model} (ha : GridAt s t δ ε Y.point α)
    (s' : Fibre (B.twist d hd) p) :
    GridAt s' t' (δ.comp (Subgroup.inclusion hi)) (ε.comp (Subgroup.inclusion hi))
      ((Tate.twistEquiv B hd Y.qd).symm (part Y)) (row Y hd p α) := by
  obtain ⟨γ,β,hγ,hact,hp,hq,hr⟩ := ha
  refine ⟨row Y hd q γ, fun i j ↦
    term Y hd (sign Y q * sign Y p) (β i j) (β (-i) (-j)),
    row_at Y hd h hi hj hk hε hγ, ?_, ?_, ?_, ?_⟩
  · intro u i j
    let w := Subgroup.inclusion hi u
    dsimp only
    rw [term_act Y hd _ _ _ u (hj u)]
    erw [hact w, hact (reflected w), reverse Y h hδ,
      reverse Y h hε, neg_add, neg_add]
    rfl
  · intro j
    rw [mul_comm (sign Y q)]
    exact term_sum Y hd s' (sign Y q) (fun i ↦ β i j) (fun i ↦ β i (-j)) _ _ (hp j) (hp (-j))
  · intro i
    exact term_sum Y hd t' (sign Y p) (β i) (β (-i)) _ _ (hq i) (hq (-i))
  · intro g i j
    exact term_red Y hd hk (sign Y p) (fun σ ↦ hr σ i j) (fun σ ↦ hr σ (-i) (-j)) g

end TwoProjection

open TwoProjection

/-- Project both levels onto the component rational over the varying twist.
The second bound may still depend on the first prime and the chosen row. -/
theorem two_layers_of_part (Y : ClassPoint B D d) (h : D * d < 0) (hd : (d : ℚ) ≠ 0)
    (hr : TwoRows B Y.point (Y.qD.mul Y.qd).χ) :
    TwoLayers (B.twist d hd) ((Tate.twistEquiv B hd Y.qd).symm (part Y)) (Y.qD.mul Y.qd).χ := by
  obtain ⟨H, hnormal, hopen, hχ, N, hN⟩ := hr
  let J := H ⊓ Y.qd.χ.ker
  have hi : J ≤ H := inf_le_left
  have hj (u : J) : Y.qd.χ u = 1 := u.property.2
  have hker : IsOpen (Y.qd.χ.ker : Set GQ) :=
    Y.qd.continuous.isOpen_preimage {1} (isOpen_discrete _)
  obtain ⟨M,hM⟩ := twist_fibres_inr_away B d hd Y.qd
  refine ⟨J,inferInstance,hopen.inter hker,fun u ↦ hχ (Subgroup.inclusion hi u),max N M,?_⟩
  intro p hp _ hpχ
  obtain ⟨hpN,hpM⟩ := max_lt_iff.mp hp
  obtain ⟨s,s',hs,hk⟩ := hM p hpM
  obtain ⟨δ,hδ,α,hα,L,hL⟩ := hN p hpN hpχ s
  refine ⟨s',hs,_,restrict_rotation hδ hi,row Y hd p α,row_at Y hd h hi hj hk hδ hα,
    max L M,?_⟩
  intro q hq _ hqχ
  obtain ⟨hqL,hqM⟩ := max_lt_iff.mp hq
  obtain ⟨t,t',ht,hk'⟩ := hM q hqM
  obtain ⟨ε,hε,hβ⟩ := hL q hqL hqχ t
  exact ⟨t',ht,_,restrict_rotation hε hi,grid_at Y hd h hi hj hk' hδ hε hβ s'⟩

#print axioms two_layers_of_part

end PrimeTwists.Descent
