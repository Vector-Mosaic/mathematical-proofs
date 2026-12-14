module

public import PrimeTwists.CMInput

@[expose] public section

/-!
# Transfer from one infinite-order class sum to prime parameters

Choose q first. The loss from the orientation labels depends only on the
number of level primes. Next take a detecting inert prime, avoiding any
finite exceptional set of the CM data. Only then choose the extra prime
in the prescription, the lattices and the projection.
-/

noncomputable section
namespace PrimeTwists.PairedFamily
open scoped Classical WeierstrassCurve
open ComplexAdic

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ}
  {E : ShortCurve} {M : ℕ} {a : ℤ} (P : PairedFamily N w L E M a)

theorem observation (Y : ClassPoint P.B P.D (P.d P.m₀)) (hY : addOrderOf Y.point = 0)
    (u b : ℕ) (hb : b ≠ 0) :
    ∃ (p : ℕ) (_hp : Fact p.Prime) (s : Fibre P.B p),
      p.Coprime b ∧ p.Coprime (N P.B) ∧ 3 < p ∧ p.Coprime P.m₀ ∧
      legendreSym p (P.Δ P.m₀) = -1 ∧ u < (addOrderOf (s.red Y.point)).factorization 2 := by
  have hd := P.seed_pair.imag.trans (by decide : (-4:ℤ) < 0)
  have hA : P.D.natAbs ≠ 0 := ne_of_gt ((by decide : 0 < 4).trans P.D_large)
  have h : 6 * b * M * P.D.natAbs * P.m₀ ≠ 0 := by
    have := P.squarefree.ne_zero
    have := P.hM
    positivity
  obtain ⟨p,hp,hc,hf,hp',s,hu⟩ :=
    Kummer.exists_prime_of_proportion ((Y.detecting hd hY u).excluding h).proportion
  have : Fact p.Prime := hp'
  simp only [Nat.coprime_mul_iff_right] at hc
  obtain ⟨⟨⟨⟨h6,hb'⟩,hM⟩,hD⟩,hm⟩ := hc
  have hp3 : 3 < p := by
    by_contra! hk
    have := hp.two_le
    interval_cases p <;> norm_num at h6
  have hdiv : ¬ (p:ℤ) ∣ P.D * P.d P.m₀ := by
    rw [Int.natCast_dvd, Int.natAbs_mul, P.d_abs]
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mpr ⟨hD,hm⟩)
  have hi := Y.qD.mul_at_frob Y.qd hp s.odd hdiv
  rw [hf] at hi
  exact ⟨p,hp',s,hb',P.conductor_coprime hM,hp3,hm,hi.symm,hu⟩

theorem prime_points (hn : NewformInput embedding) {C : CMCollection} (hc : CMInput N C)
    (Y : ClassPoint P.B P.D (P.d P.m₀)) (hC : C P.B P.D (P.d P.m₀) Y)
    (hY : addOrderOf Y.point = 0) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors a r ∧
      HeegnerPair (N P.B) P.D (P.d r) ∧
      ∃ X : ClassPoint P.B P.D (P.d r), C P.B P.D (P.d r) X ∧ addOrderOf X.point = 0 := by
  obtain ⟨b,hb,hb'⟩ := hc.lifts _ _ _ P.seed_pair Y hC
  obtain ⟨q,hq,⟨t⟩⟩ := Fibre.some_fibre P.B
  let k := (N P.B).primeFactors.card + 1
  obtain ⟨p,hp,s,hb'',hN,h3,hm,hi,horder⟩ :=
    P.observation Y hY ((Nat.card t.small).factorization 2 + k + 1) b hb
  have hmp : P.m₀.Coprime (M * P.D.natAbs * p) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_mul_iff_right.mpr ⟨P.coprime,P.D_seed.symm⟩,hm.symm⟩
  obtain ⟨R⟩ := ExtendedClass.exists_of_seed (Nat.pos_of_ne_zero P.hM) P.h8
    ((by decide : 0 < 4).trans P.D_large) hp.out (hp.out.odd_of_ne_two s.odd)
    P.large P.squarefree hmp
  obtain ⟨D,hf,hM,ha⟩ := R.arithmetic
  let W := P.window R hi D hM ha
  let n₀ : Shell D := ⟨P.m₀,(ha _).mpr R.seed_allowed,P.squarefree⟩
  obtain ⟨Z,hZ,β₀,he⟩ := hb' p s hb'' hN h3 D P.ε W n₀ rfl
  have h2 := dvd_trans (by decide : 2 ∣ 8) W.eight
  have h := Z.prime_points P.D_mod t hn hf h2 n₀ β₀ (by rw [he]; exact horder)
  apply h.mono
  rintro r _ ⟨hr,β,hβ⟩
  have hr' := (ha r).mp hr.1
  exact ⟨R.coprime_M hr',P.localSeed.trans (R.local_of_allowed hr'),W.pair ⟨r,hr⟩,
    Z.Y ⟨r,hr⟩ β,hZ ⟨r,hr⟩ β,hβ⟩

#print axioms observation
#print axioms prime_points
end PrimeTwists.PairedFamily
