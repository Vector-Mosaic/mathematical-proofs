import KDHecke
import KDPrincipal
import KDLinearNumber
import ECClassical
import QRGrid
import QRDoubleGal
import QRDoubleRed

/-!
# Two successive layers of a weighted CM sum

A single subgroup fixes all the marked curves and their transports.
Choose a compatible numbering separately at each sufficiently large
inert prime. For a pair of primes use the two numberings on the same
source curves. Each trace has a translation independent of the source,
which disappears because the coefficients have sum zero.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny Filter
open scoped Classical NumberField WeierstrassCurve Topology

variable {B : ShortCurve} {n p q : ℕ} {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K}

private theorem weighted_trace {I J G : Type} [Fintype I] [Fintype J] [AddCommGroup G]
    (c : I → ℤ) (hz : ∑ i, c i = 0) (a : ℤ) (R : G) (X : I → G) (Y : I → J → G)
    (h : ∀ i, ∑ j, Y i j = a • X i + R) :
    (∑ j, ∑ i, c i • Y i j) = a • ∑ i, c i • X i := by
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h, zsmul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    hz, zero_smul, add_zero]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (c i) a (X i)

/-- All the choices at one prime, including one common translation and
a numbering on each curve. The numbering will be reused in the grid. -/
private structure AuxRow (P : Parameter B n) (D : Family Tate.K F (cmType τ))
    [Fact p.Prime] (s : Fibre B p) {H : Subgroup GQ}
    (δ : H →* Multiplicative (ZMod (p+1))) where
  large : 3 < p
  cop : p.Coprime n
  inert : legendreSym p (NumberField.discr F.K) = -1
  w : ∀ i, ZMod (p+1) ≃ Lines (D.W i) p
  move : ∀ i (g : H) (hg : (D.W i).map g.val.toRingHom = D.W i) k,
    Wheel.move (galTorsion hg p) (w i k) = w i ((δ g).toAdd + k)
  v : Values n s
  hv : ∀ (M : Good s) (X : M.up), addOrderOf X = n →
    v.atPair M.bar (M.red X) = s.red (P.overQbar M.W X)
  R : Tate.Points B.model
  trace : ∀ (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → ∀ r : ZMod (p+1) ≃ Lines W p,
      (∑ k, neighbor P W T (r k)) = fibreTrace s • P.overQbar W T + R

private theorem coprime_of_small {p m : ℕ} [hp : Fact p.Prime] (h : m < p) (hm : m ≠ 0) :
    p.Coprime m :=
  hp.out.coprime_iff_not_dvd.mpr fun h' => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h')

private theorem choose_aux_rows [NeZero n] (P : Parameter B n)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (hreal : Tate.conjugation Tate.embedding (D.W 1).j = (D.W 1).j)
    (T : ∀ i, (D.W i).toAffine.Point) (κ : QuadraticAction (NumberField.discr F.K)) :
    ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧ (∀ h : H, κ.χ h = 1) ∧
    (∀ i (g : H), ∃ hg : (D.W i).map g.val.toRingHom = D.W i, galPoint hg (T i) = T i) ∧
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], κ.χ (frob p) = -1 → ∀ s : Fibre B p,
      ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H κ.χ p δ ∧ Nonempty (AuxRow P D s δ) := by
  let e := fun i => Classical.choice (family_from_principal D i)
  obtain ⟨H,hH,ho,hfix,hχ,N,hN⟩ := principal_numbered D hs hreal κ
    (Stabilizes D T e) (near_stabilizes D T e)
  let f := fun i => (e i).degree
  let d := Finset.univ.sup f
  obtain ⟨M,hM⟩ := Hecke.trace_law P (NeZero.ne n)
  obtain ⟨b,hb,cover⟩ := spread_cover P.covers
  refine ⟨H,hH,ho,hχ,fun i g => ⟨(hfix g i).1,(hfix g i).2.1 _⟩,
    3 + N + d + n + M + b + (NumberField.discr F.K).natAbs,?_⟩
  intro p hp hp' hχp s
  have hc : p.Coprime n := coprime_of_small (by omega) (NeZero.ne _)
  have hd : p.Coprime (NumberField.discr F.K).natAbs :=
    coprime_of_small (by omega) (Int.natAbs_ne_zero.mpr κ.nonzero)
  have hi : legendreSym p (NumberField.discr F.K) = -1 :=
    (κ.at_frob_of_coprime hp'.out s.odd hd).symm.trans (by rw [hχp]; rfl)
  obtain ⟨δ,hδ,hw⟩ := hN p (by omega) hi
  have hb' : (b : s.field) ≠ 0 := fun hz =>
    hp'.out.coprime_iff_not_dvd.mp (coprime_of_small (by omega) hb)
      ((CharP.cast_eq_zero_iff s.field p b).mp hz)
  obtain ⟨v,hv⟩ := P.make_values s hc (cover s.field hb')
  obtain ⟨R,hR⟩ := hM p (by omega) s
  have hW (i : F.Pic) (u : H) := (hfix u i).1
  have numbered (i : F.Pic) : Numbered (D.W i) δ := by
    have hdeg : f i ≤ d := Finset.le_sup (f := f) (Finset.mem_univ i)
    have hcop : (e i).degree.Coprime p :=
      (coprime_of_small (show f i < p by omega) (e i).degree_ne_zero).symm
    exact numbered_transport (e i) hcop (hW 1) (hW i)
      (fun u => (hfix u i).2.2 _ _) hw
  unfold Numbered at numbered
  choose w hw' using numbered
  exact ⟨δ,hδ,⟨⟨by omega,hc,hi,w,hw',v,hv,R,hR⟩⟩⟩

section Rows
variable {P : Parameter B n} {D : Family Tate.K F (cmType τ)}
    {H : Subgroup GQ} [Fact p.Prime] {s : Fibre B p}
    {δ : H →* Multiplicative (ZMod (p+1))} (A : AuxRow P D s δ)
    (hs : SplitField n F) (T : ∀ i, (D.W i).toAffine.Point)
    (ht : ∀ i, addOrderOf (T i) = n)
    (hfix : ∀ i (g : H), ∃ hg : (D.W i).map g.val.toRingHom = D.W i, galPoint hg (T i) = T i)
    (c : F.Pic → ℤ) (hz : ∑ i, c i = 0)

private def AuxRow.points (k : ZMod (p+1)) : Tate.Points B.model :=
  ∑ i, c i • neighbor P (D.W i) (T i) (A.w i k)

include hs ht hfix hz in
private theorem AuxRow.row :
    RowAt s δ (∑ i, c i • P.overQbar (D.W i) (T i)) (A.points T c) := by
  refine ⟨?_,?_,?_⟩
  · intro g k
    simp only [points, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hg,hT⟩ := hfix i g
    rw [act_neighbor P _ _ _ (ht i) A.cop hg hT, A.move i g]
  · exact weighted_trace c hz (fibreTrace s) A.R _
      (fun i k => neighbor P (D.W i) (T i) (A.w i k)) fun i => A.trace _ _ (ht i) _
  · intro g k
    simp only [points, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [red_act_neighbor_all P _ _ _ (ht i) A.cop g A.v A.hv
      (cm_inert_model s A.large D hs A.inert i g)]

variable [Fact q.Prime] {t : Fibre B q} {ε : H →* Multiplicative (ZMod (q+1))}
    (E : AuxRow P D t ε) (hpq : p ≠ q)

private def AuxRow.product (k : ZMod (p+1)) (l : ZMod (q+1)) : Tate.Points B.model :=
  ∑ i, c i • doubleNeighbor P (D.W i) (T i) (A.w i k) (E.w i l) hpq

include ht hz in
private theorem AuxRow.sum_second (k : ZMod (p+1)) :
    (∑ l, A.product T c E hpq k l) = fibreTrace t • A.points T c k := by
  refine weighted_trace c hz (fibreTrace t) E.R
    (fun i => neighbor P (D.W i) (T i) (A.w i k))
    (fun i l => doubleNeighbor P (D.W i) (T i) (A.w i k) (E.w i l) hpq) ?_
  intro i
  rw [neighbor_lineProjection]
  exact E.trace _ _ (lineProjection_order _ _ (A.w i k) (ht i) A.cop)
    ((E.w i).trans (lineTransport _ (A.w i k) hpq))

include ht hz in
private theorem AuxRow.sum_first (l : ZMod (q+1)) :
    (∑ k, A.product T c E hpq k l) = fibreTrace s • E.points T c l := by
  rw [← E.sum_second T ht c hz A hpq.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold product
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [doubleNeighbor_swap P _ _ _ _ hpq (ht i) A.cop E.cop]

include ht hfix in
private theorem AuxRow.action (g : H) (k : ZMod (p+1)) (l : ZMod (q+1)) :
    Tate.act B.model g (A.product T c E hpq k l) =
      A.product T c E hpq ((δ g).toAdd + k) ((ε g).toAdd + l) := by
  simp only [product, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hg,hT⟩ := hfix i g
  rw [act_doubleNeighbor P _ _ _ _ hpq (ht i) A.cop E.cop hg hT,
    A.move i g, E.move i g]

include hs ht hfix hz E hpq in
private theorem AuxRow.grid :
    GridAt s t δ ε (∑ i, c i • P.overQbar (D.W i) (T i)) (A.points T c) := by
  refine ⟨E.points T c, A.product T c E hpq, E.row hs T ht hfix c hz,
    A.action T ht hfix c E hpq, A.sum_first T ht c hz E hpq, A.sum_second T ht c hz E hpq, ?_⟩
  intro g k l
  simp only [product, points, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [red_act_doubleNeighbor P t E.large s.odd hpq A.cop E.cop D hs E.inert i
    (T i) (ht i) (A.w i k) (E.w i l) g E.v E.hv]

end Rows

/-- Choose the first row before the second prime. The same subgroup and
the same first numbering work at every subsequent larger inert prime. -/
theorem two_family_rows [NeZero n] (P : Parameter B n)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (hreal : Tate.conjugation Tate.embedding (D.W 1).j = (D.W 1).j)
    (T : ∀ i, (D.W i).toAffine.Point) (ht : ∀ i, addOrderOf (T i) = n)
    (c : F.Pic → ℤ) (hz : ∑ i, c i = 0) (κ : QuadraticAction (NumberField.discr F.K)) :
    TwoRows B (∑ i, c i • P.overQbar (D.W i) (T i)) κ.χ := by
  obtain ⟨H,hH,ho,hχ,hfix,N,hN⟩ := choose_aux_rows P D hs hreal T κ
  refine ⟨H,hH,ho,hχ,N,?_⟩
  intro p hp hp' hi s
  obtain ⟨δ,hδ,⟨A⟩⟩ := hN p hp hi s
  refine ⟨δ,hδ,A.points T c,A.row hs T ht hfix c hz,p,?_⟩
  intro q hq hq' hj t
  obtain ⟨ε,hε,⟨E⟩⟩ := hN q (hp.trans hq) hj t
  exact ⟨ε,hε,A.grid hs T ht hfix c hz E hq.ne⟩

theorem two_image_rows [NeZero n] (P : Parameter B n)
    (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n)
    (c : F.Pic → ℤ) (hz : ∑ i, c i = 0) (κ : QuadraticAction (NumberField.discr F.K)) :
    TwoRows B (∑ i, c i • P.images F q i) κ.χ := by
  let A := models (embeddings F) hs
  choose T ht _ hT using fun i => A.sample_spec P hs q i
  have hx (i : F.Pic) : P.images F q i = P.overQbar (A.D.W i) (T i) :=
    (P.images_eq hs q i).trans (hT i).symm
  simp_rw [hx]
  exact two_family_rows P A.D hs (principal_j_real hs) T ht c hz κ

/-- Nontriviality of the genus character cancels both translations. -/
theorem two_sheet_rows {D d : ℤ} (P : Parameter B (conductor B))
    {X : Images} (hx : Parametrizes B P X) (S : Sheet B D d) (κ : QuadraticAction (D*d)) :
    TwoRows B (S.value X) κ.χ := by
  have hs : SplitField (conductor B) S.F := by
    unfold SplitField
    rw [S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  have hn := genus_nontrivial S (artin_at (specialization P hx).cm.split)
  have hj : ∃ j, S.genus j = -1 := by
    by_contra! h
    exact hn (MonoidHom.ext fun i => (Int.units_eq_one_or _).resolve_right (h i))
  obtain ⟨j,hj⟩ := hj
  have hz : ∑ i, (S.genus i : ℤ) = 0 := by
    have h : (∑ i, (S.genus (j * i) : ℤ)) = ∑ i, (S.genus i : ℤ) :=
      Equiv.sum_comp (Equiv.mulLeft j) (fun i => (S.genus i : ℤ))
    simp only [map_mul, hj, Units.val_neg, neg_one_mul, Finset.sum_neg_distrib] at h
    omega
  rw [Sheet.value, Sheet.points]
  simp_rw [hx _ hs]
  revert κ
  rw [← S.disc]
  intro κ
  exact two_image_rows P hs S.quotient (fun i => (S.genus i : ℤ)) hz κ

#print axioms two_family_rows
#print axioms two_image_rows
#print axioms two_sheet_rows
end PrimeTwists.Descent
