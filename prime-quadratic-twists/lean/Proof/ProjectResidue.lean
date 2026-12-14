import ProjectionBase
import PrimeTwists.Geometry

/-!
# Detection after removing the fixed twist

The sign attached to Frobenius is read from the fixed character. It is
the same at all indices and orientations. Project the reduced theta
coefficients by a single endomorphism before cyclic projection. The
auxiliary torsion test is applied to the projected point itself.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve
open ComplexAdic LatticeTheta ZLattice OrientationCube

variable {B : ShortCurve} {δ e : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (s : Fibre B p) (t : Fibre B q)

/-- Frobenius preserves the group fixed by its square. -/
def smallF : s.small →+ s.small :=
  (s.F.toAddMonoidHom.comp s.small.subtype).codRestrict s.small fun x => by
    change s.F (s.F (s.F x.val)) = s.F x.val
    exact congrArg s.F x.property

def removeFixed (a : ℤ) : s.small →+ s.small :=
  AddMonoidHom.id s.small - a • smallF s

theorem removeFixed_apply (a : ℤ) (x : s.small) :
    (removeFixed s a x).val = x.val - a • s.F x.val := by
  change s.small.subtype (x - a • smallF s x) = _
  rw [map_sub, map_zsmul]
  rfl

/-- The point being tested is the varying component. The reduction of its
individual class images need not descend to the auxiliary field. -/
def testPoint (P : Tate.Points B.model)
    (hs : P ∈ s.source) (ht : P ∈ t.source)
    (v : s.small) (hv : v.val = s.red P ∨ v.val = -s.red P) :
    Reductions s.small t.small where
  Y := ↥(s.source ⊓ t.source)
  point := ⟨P, hs, ht⟩
  fixed := t.onSource.comp (AddSubgroup.inclusion inf_le_right)
  faithful := by
    intro x n hx hz
    apply Subtype.ext
    apply t.faithful x n
    · exact congrArg Subtype.val hx
    · exact congrArg Subtype.val hz
  reduce := s.onSource.comp (AddSubgroup.inclusion inf_le_left)
  value := v
  signed := hv.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

variable {H : Type} [CommGroup H] {D : Prescription GQ H} {d : Shell D → ℤ}
    {hs : Squarefree δ.natAbs} {hM : δ.natAbs ∣ D.M} {k : ℕ} {s : Fibre B p}
    (Z : Geometry D δ d s k hs hM) (hδ : δ ≡ 1 [ZMOD 4])

include hδ in
/-- The same projection on the finite group works in every shell.
The two hypotheses refer to points over the algebraic closure. -/
theorem propagate_part (hn : NewformInput embedding) (hf : D.frob = frob)
    (h2 : 2 ∣ D.M) (n₀ : Shell D) (β₀ : Labels k) (a : ℤ)
    (hat : ∀ m β, part (Z.Y m β) = (Z.Y m β).point -
      a • Tate.act B.model (frob p) (Z.Y m β).point)
    (hfix : ∀ m β g, Tate.act B.model (g ^ 2) (part (Z.Y m β)) = part (Z.Y m β))
    (large : (Nat.card t.small).factorization 2 + k + 1 <
      (addOrderOf (s.red (part (Z.Y n₀ β₀)))).factorization 2) :
    ChebotarevClass fun r => ∃ h : D.allowed r ∧ Squarefree r,
      ∃ β, addOrderOf (part (Z.Y ⟨r,h⟩ β)) = 0 := by
  let ρ := removeFixed s a
  let v (m : Shell D) (β : Labels k) := ρ ((Z.W m).data.value β)
  have hv (m : Shell D) (β : Labels k) :
      (v m β).val = s.red (part (Z.Y m β)) ∨
      (v m β).val = -s.red (part (Z.Y m β)) := by
    have h : ((Z.W m).data.value β).val = s.red (Z.Y m β).point ∨
        ((Z.W m).data.value β).val = -s.red (Z.Y m β).point :=
      (Z.reductions hδ t m β).signed.imp (fun e => congrArg Subtype.val e)
        (fun e => congrArg Subtype.val e)
    dsimp only [v, ρ]
    rw [removeFixed_apply, hat, map_sub, map_zsmul, ← s.equivariant]
    rcases h with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, map_neg, zsmul_neg, neg_sub_neg, neg_sub])
  let z (m : Shell D) (β : Labels k) :=
    testPoint s t (part (Z.Y m β)) (s.mem_source (hfix m β _))
      (t.mem_source (hfix m β _)) (v m β) (hv m β)
  have h := nontorsion_class z n₀ β₀
    (by
      let x : s.source := ⟨part (Z.Y n₀ β₀),s.mem_source (hfix n₀ β₀ _)⟩
      change _ < (addOrderOf (s.onSource x)).factorization 2
      rw [s.onSource_order]
      exact large)
    (fun _ π => Z.L.realizes (fun i => (Z.S i).data hs hM) hδ hs hn hf hM h2 Z.signs
      (π.comp ρ) n₀ β₀)
  rw [hf] at h
  apply h.arithmetic.mono
  rintro r _ ⟨hr,β,hβ⟩
  refine ⟨hr,β,?_⟩
  let L := s.source ⊓ t.source
  have ho := addOrderOf_injective L.subtype L.subtype_injective (z ⟨r,hr⟩ β).point
  exact ho.trans hβ

#print axioms propagate_part
end PrimeTwists.Varying
