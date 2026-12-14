import XWalk
import XFamily
import XGraph
import XDot
import XPic

/-!
# The alternating sum on the packet of discriminant minus thirty-nine

The four isogenies visit each ideal class exactly once. The comparison
with the graph keeps a compatible choice of point, then the image
forgets that choice.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors


private theorem four_sum {G M : Type} [CommGroup G] [Fintype G] [AddCommGroup M]
    (χ : G →* ℤˣ) (j : G) (hc : Fintype.card G = 4) (ho : orderOf j = 4) (hg : χ j = -1)
    (f : G → M) :
    (∑ i : G, (χ i : ℤ) • f i) = f 1 - f (j^3) + f (j^2) - f j := by
  have inj := pow_injOn_Iio_orderOf (x := j)
  have h (a b : ℕ) (ha : a < 4) (hb : b < 4) (hn : a ≠ b) : j ^ a ≠ j ^ b :=
    fun e => hn (inj (show a < orderOf j by omega) (show b < orderOf j by omega) e)
  have h₀ : (1 : G) ∉ ({j^3,j^2,j} : Finset G) := by
    simpa using (show j^0 ≠ j^3 ∧ j^0 ≠ j^2 ∧ j^0 ≠ j^1 from
      ⟨h 0 3 (by decide) (by decide) (by decide),h 0 2 (by decide) (by decide) (by decide),
       h 0 1 (by decide) (by decide) (by decide)⟩)
  have h₃ : j^3 ∉ ({j^2,j} : Finset G) := by
    simpa using (show j^3 ≠ j^2 ∧ j^3 ≠ j^1 from
      ⟨h 3 2 (by decide) (by decide) (by decide),h 3 1 (by decide) (by decide) (by decide)⟩)
  have h₂ : j^2 ∉ ({j} : Finset G) := by simpa using h 2 1 (by decide) (by decide) (by decide)
  have hu : ({1,j^3,j^2,j} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₃,
      Finset.card_insert_of_notMem h₂, Finset.card_singleton,hc]
  rw [← hu, Finset.sum_insert h₀, Finset.sum_insert h₃, Finset.sum_insert h₂,
    Finset.sum_singleton]
  simp [hg,sub_eq_add_neg,add_assoc]

theorem packet (s : Fibre E 103) (F : Domain) (hd : NumberField.discr F.K = -39)
    (hs : SplitField 11 F) (q : 𝓞 F.K →ₐ[ℤ] ZMod 11)
    (α : 𝓞 F.K) (ha : α^2 = 5*α - 16) (hn : (Algebra.norm ℤ α).natAbs = 16)
    (hq : q α = -1) (hρ : residue s F (embeddings F) (3+2*α) = 0)
    (hπ : Ideal.absNorm (Ideal.span {3+2*α}) = 103)
    (χ : F.Pic →* ℤˣ) (hχ : ∀ I : F.A, Ideal.absNorm I.val = 2 → χ (ClassGroup.mk0 I) = -1) :
    let Y := s.red (∑ i, (χ i : ℤ) • param11.images F q i)
    (6:ℕ) • Y = 0 ∧ (3:ℕ) • Y ≠ 0 := by
  obtain ⟨J,hJ,hJ',ho⟩ := ideal39 F hd α ha hn
  obtain ⟨D,hD⟩ := param11_family hs s q
  have hc : (11 : s.field) ≠ 0 := by
    exact_mod_cast (show ((11:ℕ) : s.field) ≠ 0 from fun he =>
      (by decide : ¬ 103 ∣ 11) ((CharP.cast_eq_zero_iff s.field 103 _).mp he))
  obtain ⟨T,ht,hT,_⟩ := unique_line (D.action 1) hs hc q
  obtain ⟨A,B,C,Z,U,V,W,hA,hAB,hBC,hCZ,hZA,hU,lU,hV,lV,hW,lW,mT,mU,mV,mW⟩ :=
    has_walk D hd J α hJ' hJ ho q hq hπ hρ T ht hT
  let f := (toSmall s).comp (mapDot s.field)
  have fi : Function.Injective f := (toSmall_injective s).comp (mapDot_injective s.field)
  have e : s.red (∑ i, (χ i : ℤ) • param11.images F q i) =
      f (dot A - dot B + dot C - dot Z) := by
    rw [four_sum χ _ (pic39 F hd) ho (hχ J hJ),map_sub,map_add,map_sub,hD _ T ht hT,
      hD _ U hU lU,hD _ V hV lV,hD _ W hW lW]
    simp only [f, AddMonoidHom.comp_apply,map_sub,map_add,mapDot_out s.field mT,
      mapDot_out s.field mU,mapDot_out s.field mV,mapDot_out s.field mW]
  obtain ⟨h,h'⟩ := listed_order (Enumeration.cycle hA hAB hBC hCZ hZA)
  dsimp only
  rw [e, ← map_nsmul, ← map_nsmul]
  exact ⟨by rw [h,map_zero],fun he => h' (fi (he.trans (map_zero _).symm))⟩

#print axioms packet
end PrimeTwists.Marked11
