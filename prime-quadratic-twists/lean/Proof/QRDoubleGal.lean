import QRDouble

/-!
# Galois action on quotients by two cyclic subgroups

Map the degree-pq isogeny along a stabilizer of the marked source.
The conjugate map kills both transported lines, so it computes the
parameter on the corresponding double quotient. Its target need not
be fixed by the stabilizer.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti Isogeny WeierstrassCurve.Affine Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {W A : WeierstrassCurve Tate.K} [W.IsElliptic] [A.IsElliptic]
  {g : GQ}

omit [W.IsElliptic] in
private theorem change_source {W' : WeierstrassCurve Tate.K} [W'.IsElliptic]
    (h : W' = W) (φ : Isogeny W'.toAffine A.toAffine) :
    ∃ ψ : Isogeny W.toAffine A.toAffine, ψ.degree = φ.degree ∧ ∀ X,
      ψ.toPointHom
        ((AddEquiv.cast (M := fun D : WeierstrassCurve Tate.K => D.toAffine.Point) h) X) =
        φ.toPointHom X := by
  subst W'
  exact ⟨φ, rfl, fun _ => rfl⟩

/-- Conjugation preserves the marked value and transports every torsion
line killed by the isogeny. -/
theorem conjugate_marked_quotient {B : ShortCurve} {n : ℕ} (P : Parameter B n)
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (hg : W.map g.toRingHom = W) (hT : galPoint hg T = T)
    (φ : Isogeny W.toAffine A.toAffine) (hc : φ.degree.Coprime n) :
    ∃ ψ : Isogeny W.toAffine (A.map g.toRingHom).toAffine,
      ψ.degree = φ.degree ∧
      (∀ {r : ℕ} [Fact r.Prime] (U : Lines W r),
        (∀ X ∈ U.val, φ.toPointHom X.val = 0) →
        ∀ Y ∈ (Wheel.move (galTorsion hg r) U).val, ψ.toPointHom Y.val = 0) ∧
      Tate.act B.model g (P.overQbar A (φ.toPointHom T)) =
        P.overQbar (A.map g.toRingHom) (ψ.toPointHom T) := by
  obtain ⟨ψ,hd,hψ⟩ := change_source hg (φ.map g.toRingHom)
  have comm (X : W.toAffine.Point) :
      ψ.toPointHom (galPoint hg X) = (φ.toPointHom X).mapAlong g.toRingHom
        g.toRingHom.injective := by
    rw [galPoint, hψ, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map,
      Hom.pointMap_map, Hom.pointMap_ofIsogeny_eq_toPointHom]
  refine ⟨ψ, hd.trans (φ.degree_map _), ?_, ?_⟩
  · rintro r _ U hk _ ⟨X,hX,rfl⟩
    change ψ.toPointHom (galPoint hg X.val) = 0
    rw [comm, hk X hX, Point.mapAlong_zero]
  · have ho := preserved_order φ hc T ht
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at ho
    have hm := comm T
    rw [hT] at hm
    rw [hm]
    exact (P.overQbar_galois A _ ho g).symm

#print axioms conjugate_marked_quotient


/-- The same Galois element acts on both cyclic kernels of the
degree-pq quotient. Only the source equation and marking are fixed. -/
theorem act_doubleNeighbor {B : ShortCurve} {n p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Parameter B n) (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (T : W.toAffine.Point) (U : Lines W p) (V : Lines W q)
    (hpq : p ≠ q) (ht : addOrderOf T = n) (hc : p.Coprime n) (hd : q.Coprime n)
    (hg : W.map g.toRingHom = W) (hT : galPoint hg T = T) :
    Tate.act B.model g (doubleNeighbor P W T U V hpq) =
      doubleNeighbor P W T (Wheel.move (galTorsion hg p) U)
        (Wheel.move (galTorsion hg q) V) hpq := by
  obtain ⟨A,hA,φ,hφ,hU,hV,he⟩ := doubleNeighbor_exists P W T U V hpq
  obtain ⟨ψ,hdeg,hkill,hvalue⟩ := conjugate_marked_quotient P T ht hg hT φ
    (by rw [hφ]; exact hc.mul_left hd)
  rw [he, hvalue]
  exact (doubleNeighbor_eq P W T (Wheel.move (galTorsion hg p) U)
    (Wheel.move (galTorsion hg q) V) hpq ht hc hd ψ (hdeg.trans hφ)
    (hkill U hU) (hkill V hV)).symm

#print axioms act_doubleNeighbor

end PrimeTwists.Descent
