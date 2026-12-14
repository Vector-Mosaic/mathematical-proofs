import SFRGrid
import SIRFull
import QRFamily

/-!
# Simultaneous full inertia for the rows of a genus sum

The fixed subgroup and the numberings are those of the two-prime
construction. Each principal numbering is transitive on inertia once
the prime exceeds a single additional threshold. No choice at the
second prime affects the first row.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent Canonical Elliptic Elliptic.Specialize
open scoped Classical NumberField WeierstrassCurve

open private choose_aux_rows AuxRow AuxRow.move AuxRow.w AuxRow.inert
  AuxRow.row AuxRow.points AuxRow.grid from QRFamily

variable {B : ShortCurve} {n : ℕ} {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K}

/-- Impose the extra bound on both auxiliary primes while keeping the
original subgroup, row and grid. -/
theorem ramified_family_rows [NeZero n] (P : Parameter B n)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (hreal : Tate.conjugation Tate.embedding (D.W 1).j = (D.W 1).j)
    (T : ∀ i, (D.W i).toAffine.Point) (ht : ∀ i, addOrderOf (T i) = n)
    (c : F.Pic → ℤ) (hz : ∑ i, c i = 0) (κ : QuadraticAction (NumberField.discr F.K)) :
    RamifiedRows B (∑ i, c i • P.overQbar (D.W i) (T i)) κ.χ := by
  obtain ⟨H,hH,ho,hχ,hfix,N,hN⟩ := choose_aux_rows P D hs hreal T κ
  obtain ⟨M,hM⟩ := eventually_full D hs H ho (fun u => (hfix 1 u).choose)
  refine ⟨H,hH,ho,hχ,max N M,?_⟩
  intro p hp _ hi s
  obtain ⟨hpN,hpM⟩ := max_lt_iff.mp hp
  obtain ⟨δ,hδ,⟨A⟩⟩ := hN p hpN hi s
  have hf := hM p hpM (AuxRow.inert A) δ ⟨AuxRow.w A 1, AuxRow.move A 1⟩
  refine ⟨δ,hf,hδ,AuxRow.points A T c,AuxRow.row A hs T ht hfix c hz,p,?_⟩
  intro q hq _ hj t
  obtain ⟨ε,hε,⟨E⟩⟩ := hN q (hpN.trans hq) hj t
  have hg := hM q (hpM.trans hq) (AuxRow.inert E) ε ⟨AuxRow.w E 1, AuxRow.move E 1⟩
  exact ⟨ε,hg,hε,AuxRow.grid A hs T ht hfix c hz E hq.ne⟩

theorem ramified_image_rows [NeZero n] (P : Parameter B n)
    (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n)
    (c : F.Pic → ℤ) (hz : ∑ i, c i = 0) (κ : QuadraticAction (NumberField.discr F.K)) :
    RamifiedRows B (∑ i, c i • P.images F q i) κ.χ := by
  let A := models (embeddings F) hs
  choose T ht _ hT using fun i => A.sample_spec P hs q i
  have hx (i : F.Pic) : P.images F q i = P.overQbar (A.D.W i) (T i) :=
    (P.images_eq hs q i).trans (hT i).symm
  simp_rw [hx]
  exact ramified_family_rows P A.D hs (principal_j_real hs) T ht c hz κ

variable {D d : ℤ} {X : Images}

/-- The genus weights have sum zero, so the two Hecke translations cancel. -/
theorem ramified_sheet_rows (P : Parameter B (conductor B))
    (hx : Parametrizes B P X) (S : Sheet B D d) (κ : QuadraticAction (D*d)) :
    RamifiedRows B (S.value X) κ.χ := by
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
  exact ramified_image_rows P hs S.quotient (fun i => (S.genus i : ℤ)) hz κ

theorem ramified_collection_rows (P : Parameter B (conductor B))
    (hx : Parametrizes B P X) (Y : ClassPoint B D d) (hC : collection X B D d Y) :
    RamifiedRows B Y.point (Y.qD.mul Y.qd).χ := by
  obtain ⟨S,R,Z,a,rfl⟩ := hC
  have he : S.value X = (Z.toClass a).point := (S.value_eq R X).trans Z.h
  rw [← he]
  exact ramified_sheet_rows P hx S _

#print axioms ramified_family_rows
#print axioms ramified_sheet_rows
#print axioms ramified_collection_rows

end PrimeTwists.ShaProof
