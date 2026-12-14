import KDWheelGal

/-!
# Transport of prime-order subgroups

Taking the image under a linear equivalence permutes the lines. This is
functorial in the equivalence and therefore respects intertwining maps.
-/

noncomputable section

namespace PrimeTwists.Descent.Wheel

variable {p : ℕ} [Fact p.Prime]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module (ZMod p) A] [Module (ZMod p) B] [Module (ZMod p) C]

private def image (f : A ≃ₗ[ZMod p] B) (S : KDSubgroup p A) : KDSubgroup p B :=
  ⟨S.val.map f.toLinearMap.toAddMonoidHom,
    (AddSubgroup.card_map_of_injective f.injective).trans S.property⟩

private theorem image_trans (f : A ≃ₗ[ZMod p] B) (g : B ≃ₗ[ZMod p] C) (S : KDSubgroup p A) :
    image (f.trans g) S = image g (image f S) :=
  Subtype.ext (AddSubgroup.map_map S.val g.toLinearMap.toAddMonoidHom
    f.toLinearMap.toAddMonoidHom).symm

private theorem image_refl (S : KDSubgroup p A) :
    image (LinearEquiv.refl (ZMod p) A) S = S :=
  Subtype.ext S.val.map_id

/-- The induced equivalence of subgroups of order p. -/
def transport (f : A ≃ₗ[ZMod p] B) : KDSubgroup p A ≃ KDSubgroup p B where
  toFun := image f
  invFun := image f.symm
  left_inv S := by rw [← image_trans, LinearEquiv.self_trans_symm, image_refl]
  right_inv S := by rw [← image_trans, LinearEquiv.symm_trans_self, image_refl]

theorem transport_val (f : A ≃ₗ[ZMod p] B) (S : KDSubgroup p A) :
    (transport f S).val = S.val.map f.toLinearMap.toAddMonoidHom := rfl

@[simp] theorem mem_transport (f : A ≃ₗ[ZMod p] B) (S : KDSubgroup p A) (x : A) :
    f x ∈ (transport f S).val ↔ x ∈ S.val := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact f.injective he ▸ hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem transport_eq_move (f : A ≃ₗ[ZMod p] A) (S : KDSubgroup p A) :
    transport f S = move f S := rfl

theorem transport_trans (f : A ≃ₗ[ZMod p] B) (g : B ≃ₗ[ZMod p] C) (S : KDSubgroup p A) :
    transport (f.trans g) S = transport g (transport f S) :=
  image_trans f g S

/-- An intertwiner on points is also an intertwiner on the subgroups of order p. -/
theorem transport_move (f : A ≃ₗ[ZMod p] B) (u : A ≃ₗ[ZMod p] A) (v : B ≃ₗ[ZMod p] B)
    (h : ∀ x, f (u x) = v (f x)) (S : KDSubgroup p A) :
    transport f (move u S) = move v (transport f S) := by
  have he : u.trans f = f.trans v := LinearEquiv.ext h
  change transport f (transport u S) = transport v (transport f S)
  rw [← transport_trans, ← transport_trans, he]

#print axioms transport
#print axioms mem_transport
#print axioms transport_move

end PrimeTwists.Descent.Wheel
