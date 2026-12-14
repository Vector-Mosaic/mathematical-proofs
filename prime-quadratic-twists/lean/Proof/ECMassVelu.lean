import ECMassVeluTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular

/-!
# Lower bound on the number of labelled supersingular maps

Each of the d distinct subgroups of order d gives a Vélu quotient.
Postcomposition by any target marking preserves the kernel, so it
separates distinct subgroups. For a single subgroup, precomposition by
the quotient map is injective and hence separates distinct markings.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p d : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic]

private def postcompose (φ : Isogeny W.toAffine V.toAffine) (h : φ.degree = d) :
    AtDegree V p 1 ↪ AtDegree W p d where
  toFun x := ⟨x.1, x.2.val.comp φ, by rw [degree_comp, x.2.property, one_mul, h]⟩
  inj' := by
    rintro ⟨s,x⟩ ⟨t,y⟩ he
    obtain rfl : s = t := congrArg Sigma.fst he
    have he' := eq_of_heq (Sigma.mk.inj he).2
    have hxy : x.val.comp φ = y.val.comp φ := congrArg Subtype.val he'
    rw [show x = y from Subtype.ext (comp_right_inj.mp hxy)]

private theorem postcompose_ker (φ : Isogeny W.toAffine V.toAffine) (h : φ.degree = d)
    (hφ : Nat.card φ.ker = d) (x : AtDegree V p 1) :
    (postcompose φ h x).2.val.ker = φ.ker := by
  apply Eq.symm
  apply AddSubgroup.eq_of_le_of_card_ge (ker_le_ker_comp x.2.val φ)
  exact (card_ker_le_degree _).trans (by rw [degree_comp, x.2.property, one_mul, hφ, h])

theorem many_maps [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (mark : ∀ (V : WeierstrassCurve K) [V.IsElliptic], V.IsSupersingular p →
      Nonempty (Fin 12 ↪ AtDegree V p 1))
    (W : WeierstrassCurve K) [W.IsElliptic] (hs : W.IsSupersingular p)
    {d : ℕ} (hd : 0 < d) (hc : p.Coprime d) :
    Nonempty ((Fin d × Fin 12) ↪ AtDegree W p d) := by
  have hdK : (d : K) ≠ 0 := fun hz => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc
    ((CharP.cast_eq_zero_iff K p _).mp hz)
  obtain ⟨J,hJ⟩ := torsion_subgroups (W⁄K) hdK
  let fin (i : Fin d) : Finite (J i) :=
    Nat.finite_of_card_ne_zero ((hJ i).trans_ne hd.ne')
  let Q (i : Fin d) := veluCurve W.toAffine (J i)
  let φ (i : Fin d) : Isogeny W.toAffine (Q i).toAffine := veluIsogeny W.toAffine (J i)
  have hφ (i : Fin d) : (φ i).degree = d :=
    (degree_veluIsogeny W.toAffine (J i)).trans (hJ i)
  have hker (i : Fin d) : (φ i).ker = J i := ker_veluIsogeny W.toAffine (J i)
  have hQ (i : Fin d) : (Q i).IsSupersingular p := ((φ i).isSupersingular_iff p).mp hs
  let m (i : Fin d) := Classical.choice (mark (Q i) (hQ i))
  let f (i : Fin d) := (m i).trans (postcompose (φ i) (hφ i))
  have recover (i : Fin d) (j : Fin 12) : (f i j).2.val.ker = J i :=
    (postcompose_ker (φ i) (hφ i) (by rw [hker i, hJ i]) (m i j)).trans (hker i)
  refine ⟨⟨fun z => f z.1 z.2, ?_⟩⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change f i j = f k l at he
  obtain rfl : i = k := J.injective (by rw [← recover i j, ← recover k l, he])
  rw [(f i).injective he]

#print axioms many_maps
end PrimeTwists.Elliptic.Mass
