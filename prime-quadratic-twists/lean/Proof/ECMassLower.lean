import ECMassVelu
import ECMassLabels
import ECMassSum

/-!
# Combining the prime-to-characteristic degrees

The input curve is fixed. A map records the actual Legendre parameter
as well as its target. Its degree recovers the two block indices.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

abbrev Eligible (W V : WeierstrassCurve K) (p n : ℕ) :=
  {e : Isogeny W.toAffine V.toAffine // e.degree ≤ n^2 ∧ p.Coprime e.degree}

abbrev Pool (W : WeierstrassCurve K) (p n : ℕ) :=
  Σ t : Targets K p, Eligible W (Leg t.val) p n

def intoBall {n : ℕ} : Eligible W V p n ↪ degreeBall W V n where
  toFun e := ⟨Hom.ofIsogeny e.val, by rw [Hom.degree_ofIsogeny]; exact e.property.1⟩
  inj' _ _ he := Subtype.ext (Hom.ofIsogeny_injective (congrArg Subtype.val he))

private def includeDegree {d n : ℕ} (hd : d ≤ n^2) (hc : p.Coprime d) :
    AtDegree W p d ↪ Pool W p n where
  toFun x := ⟨x.1,x.2.val,by rw [x.2.property]; exact ⟨hd,hc⟩⟩
  inj' := by
    rintro ⟨s,x⟩ ⟨t,y⟩ he
    obtain rfl : s = t := congrArg Sigma.fst he
    have he' := eq_of_heq (Sigma.mk.inj he).2
    have hxy := congrArg Subtype.val he'
    rw [show x = y from Subtype.ext hxy]

private def weight {n : ℕ} (x : Pool W p n) : ℕ := x.2.val.degree

variable [IsAlgClosed K] [Fact p.Prime] [CharP K p]

private theorem choices (hp : 3 < p) (hW : W.IsSupersingular p)
    {m n : ℕ} (h : p*m = n^2) : Nonempty (Selections p m ↪ Pool W p n) := by
  let f (a : Fin m) (b : Fin (p - 1)) :=
    (many_maps (twelve hp) W hW (selection_prime a b).1 (selection_prime a b).2.1).some
  let g (a : Fin m) (b : Fin (p - 1)) :
      (Fin (p*a.val+b.val+1) × Fin 12) ↪ Pool W p n :=
    (f a b).trans (includeDegree ((selection_prime a b).2.2.trans_eq h)
      (selection_prime a b).2.1)
  have hw (a : Fin m) (b : Fin (p - 1)) (x : Fin (p*a.val+b.val+1) × Fin 12) :
      weight (g a b x) = p*a.val+b.val+1 := (f a b x).2.property
  refine ⟨⟨fun z => g z.1 z.2.1 z.2.2, ?_⟩⟩
  rintro ⟨a,b,x⟩ ⟨a',b',y⟩ he
  change g a b x = g a' b' y at he
  obtain ⟨rfl,rfl⟩ := selection_eq ((hw a b x).symm.trans
    ((congrArg weight he).trans (hw a' b' y)))
  rw [(g a b).injective he]

theorem lower (hp : 3 < p) (hW : W.IsSupersingular p)
    {m n : ℕ} (h : p*m = n^2) [Finite (Pool W p n)] :
    6*(p - 1)*n^4 ≤ p * Nat.card (Pool W p n) := by
  obtain ⟨e⟩ := choices hp hW h
  have hu := Nat.mul_le_mul_left p (Nat.card_le_card_of_injective _ e.injective)
  rw [selection_count p m hp, h, ← pow_mul] at hu
  exact hu

#print axioms lower
end PrimeTwists.Elliptic.Mass
