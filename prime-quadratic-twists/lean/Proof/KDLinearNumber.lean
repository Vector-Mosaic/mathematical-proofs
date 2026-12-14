import KDLinear
import KDLinearTransport
import KDNumber
import KDIsogGal

/-!
# Transport of a common numbering

A Galois-equivariant isogeny of degree prime to p induces a bijection of
the cyclic kernels of order p. In the induced numbering, the Galois action
on the target has the same translation character as on the source.
-/

noncomputable section

open scoped Classical WeierstrassCurve
open TauCeti

namespace PrimeTwists.Descent

theorem numbered_transport {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]
    {p : ℕ} [Fact p.Prime] {H : Subgroup GQ} {δ : H →* Multiplicative (ZMod (p+1))}
    (e : Isogeny W.toAffine V.toAffine) (hp : e.degree.Coprime p)
    (hW : ∀ u : H, W.map u.val.toRingHom = W)
    (hV : ∀ u : H, V.map u.val.toRingHom = V)
    (he : ∀ u : H, ∀ P, galPoint (hV u) (e.toPointHom P) = e.toPointHom (galPoint (hW u) P))
    (h : Numbered W δ) : Numbered V δ := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.trans (Wheel.transport (isogenyLinear e hp)), ?_⟩
  intro u hu i
  have hc : ∀ X, isogenyLinear e hp (galTorsion (hW u) p X) =
      galTorsion hu p (isogenyLinear e hp X) := by
    intro X
    apply Subtype.ext
    rw [isogenyLinear_apply, galTorsion_eq_galPoint, galTorsion_eq_galPoint, isogenyLinear_apply]
    exact (he u X.val).symm
  rw [Equiv.trans_apply, Equiv.trans_apply, ← Wheel.transport_move _ _ _ hc, hw u (hW u)]

#print axioms numbered_transport

end PrimeTwists.Descent
