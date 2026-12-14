import TypedReduction
import ReductionSeparation

/-!
# Recovering the action over the algebraic closure from split reduction

Only a finite set of points and their Galois conjugates is involved
for a given CM type and level. Away from finitely many primes reduction
separates that set. This permits a Frobenius congruence to be used in
place of the global Artin action.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors WeierstrassCurve
open TauCeti

theorem separates (B : ShortCurve) (Y : Set (Tate.Points B.model)) (hy : Y.Finite) :
    ∃ T : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p), p ∉ T → Set.InjOn s.red Y := by
  let _ := hy.fintype
  have hxy (x y : Y) : ∃ T : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p ∉ T → s.red x.val = s.red y.val → x.val = y.val := by
    by_cases he : x.val = y.val
    · exact ⟨∅, fun _ _ _ _ _ => he⟩
    obtain ⟨T,hT⟩ := point_away B _ (sub_ne_zero.mpr he)
    exact ⟨T, fun p _ s hp hs => False.elim (hT p s hp (by rw [map_sub, hs, sub_self]))⟩
  choose T hT using hxy
  refine ⟨Finset.univ.biUnion fun x => Finset.univ.biUnion (T x), ?_⟩
  intro p hp s ht x hx y hy he
  exact hT ⟨x,hx⟩ ⟨y,hy⟩ p s (fun h => ht (Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,h⟩⟩)) he

/-- On reducing each conjugate system of CM images at a split prime,
arithmetic Frobenius acts by translation by a degree-p prime ideal.
The two conjugate ideals have inverse classes. -/
def FrobeniusAt (B : ShortCurve) (X : Images) : Prop :=
  ∀ (F : Domain), SplitField (conductor B) F →
    ∀ q : 𝓞 F.K →ₐ[ℤ] ZMod (conductor B),
      ∃ T : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p), p ∉ T →
        kroneckerSym (NumberField.discr F.K) p = 1 → ∀ h : GQ,
        ∃ P : F.A, Ideal.absNorm P.val = p ∧
          ∀ i, s.F (s.red (Tate.act B.model h (X B F q i))) =
            s.red (Tate.act B.model h (X B F q (ClassGroup.mk0 P * i)))

abbrev FrobeniusLaw (X : Images) : Prop := ∀ B, FrobeniusAt B X

theorem artin_at {B : ShortCurve} {X : Images} (hf : FrobeniusAt B X) : ArtinAt B X := by
  intro D d S
  have hs : SplitField (conductor B) S.F := by
    rw [SplitField, S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  obtain ⟨T,ht⟩ := hf S.F hs S.quotient
  let Y := ⋃ i : S.F.Pic, Set.range fun g : GQ => Tate.act B.model g (S.points X i)
  have hy : Y.Finite := Set.finite_iUnion fun i =>
    (Tate.act_locallyConstant B.model (S.points X i)).range_finite
  have mem (i : S.F.Pic) (g : GQ) : Tate.act B.model g (S.points X i) ∈ Y :=
    Set.mem_iUnion.mpr ⟨i, g, rfl⟩
  obtain ⟨V,hV⟩ := separates B Y hy
  obtain ⟨b,hb,hb'⟩ := Fibre.away B
  refine ⟨T ∪ V ∪ b.primeFactors, ?_⟩
  intro p hp ha hsplit g
  simp only [Finset.mem_union, not_or] at ha
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s⟩ := hb' p (hp.coprime_iff_not_dvd.mpr fun h =>
    ha.2 (Nat.mem_primeFactors.mpr ⟨hp,h,hb⟩))
  obtain ⟨P,hP,hp'⟩ := ht p s ha.1.1 hsplit g⁻¹
  refine ⟨P,hP, fun i => ?_⟩
  have he := hV p s ha.1.2 (mem i (frob p * g⁻¹)) (mem (ClassGroup.mk0 P * i) g⁻¹)
    (by rw [Tate.act_mul, ← s.equivariant]; exact hp' i)
  rw [mul_assoc, Tate.act_mul, he]
  exact (Tate.act B.model g).apply_symm_apply _

theorem artin {X : Images} (hf : FrobeniusLaw X) : Artin X := fun B => artin_at (hf B)

#print axioms separates
#print axioms artin
end PrimeTwists.Canonical
