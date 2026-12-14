import PrimeTwists

/-!
# Preserving a CM seed under a change of index

The seed discriminant fixes the sign of the varying factor. Matching
its local square classes preserves splitting at the level primes and
inertness at the auxiliary prime, even for nonsquarefree indices.
-/

noncomputable section
namespace PrimeTwists.SeedWindow
open scoped Classical WeierstrassCurve

theorem abs_mul (ε : ℤˣ) (m : ℕ) : ((ε : ℤ) * (m : ℤ)).natAbs = m := by
  rcases Int.units_eq_one_or ε with he | he <;> simp [he]

/-- Construct the CM window from the local data of one Heegner pair. -/
theorem window {n : ℕ} {δ : ℤ} {ε : ℤˣ} {m₀ M : ℕ}
    (h : HeegnerPair n δ ((ε : ℤ) * m₀)) (hN : n.primeFactors ⊆ M.primeFactors)
    {p : ℕ} [Fact p.Prime] (R : ExtendedClass M m₀ δ.natAbs p)
    (hi : legendreSym p (δ * ((ε : ℤ) * m₀)) = -1)
    {H : Type} [CommGroup H] (D : Prescription GQ H)
    (hM : D.M = R.Q) (ha : ∀ k, D.allowed k ↔ R.allowed k) :
    CMWindow n δ ε p D := by
  have hneg : δ * (ε : ℤ) < 0 := by
    by_contra! hn
    have hn' := mul_nonneg hn (Int.natCast_nonneg m₀)
    rw [mul_assoc] at hn'
    exact (not_lt_of_ge hn') (h.imag.trans (by decide))
  have hsign : δ * (ε : ℤ) = -(δ.natAbs : ℤ) := by
    rcases Int.units_eq_one_or ε with he | he <;>
      simp only [he, Units.val_one, Units.val_neg, mul_one, mul_neg] at hneg ⊢ <;> omega
  have hdisc (m : ℕ) : δ * ((ε : ℤ) * m) = -(δ.natAbs : ℤ) * m := by
    rw [← mul_assoc, hsign]
  have split {m : ℕ} (hm : R.allowed m) :
      localClass n.primeFactors 1 (δ * ((ε : ℤ) * m)) := by
    have hl := ((R.local_of_allowed hm).scale (ε : ℤ)).scale δ
    exact h.split.trans ⟨hl.1, fun q hq => hl.2 q (hN hq)⟩
  refine ⟨by rw [hM]; exact R.eight_dvd_Q, by rw [hM]; exact R.A_dvd_Q,
    by rw [hM]; exact R.ell_dvd_Q, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact hN.trans (Nat.primeFactors_mono R.M_dvd_Q R.Q_pos.ne')
  · intro m hm
    rw [← hdisc]
    exact split ((ha m).mp hm)
  · intro m hm
    rw [hdisc] at hi
    exact R.inert ((ha m).mp hm) hi
  · intro m
    have hm := (ha _).mp m.property.1
    have hgt := R.gt_one hm
    refine ⟨h.big, ?_, h.fixed, ?_, h.modD, ?_, ?_, ?_, split hm⟩
    · rwa [abs_mul]
    · rw [← Int.squarefree_natAbs, abs_mul]
      exact m.property.2
    · exact (((R.local_of_allowed hm).1.mul_left (ε : ℤ)).of_dvd
        (by decide : (4 : ℤ) ∣ 8)).trans h.modd
    · rw [abs_mul]
      exact (R.coprime_A hm).symm
    · rw [hdisc, neg_mul, neg_lt_neg_iff]
      have ht : 4 < δ.natAbs * m.val :=
        (by decide : 4 < 3 * 2).trans_le (Nat.mul_le_mul h.big hgt)
      exact_mod_cast ht

end PrimeTwists.SeedWindow

namespace PrimeTwists.SeedWindow
open scoped Classical WeierstrassCurve OrderTate
open OrientationCube CMWindow ComplexAdic

set_option maxHeartbeats 1500000

/-- Orient the lifts at a prime detecting a chosen genus eigenpoint P.
Both the full sum and its component on one twist satisfy the required
restricted Galois law. The initial orientation retains the full sum. -/
theorem find_window {q : ℕ} [Fact q.Prime]
    {C : CMCollection} {B : ShortCurve} {n M m₀ : ℕ} {δ : ℤ} {ε : ℤˣ}
    (hn : n ≠ 0) (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : n.primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (h : HeegnerPair n δ ((ε : ℤ) * m₀))
    (Y : ClassPoint B δ ((ε : ℤ) * m₀))
    (hC : C B δ ((ε : ℤ) * m₀) Y)
    (P : Tate.Points B.model)
    (hP : ∀ g : GQ, Y.qD.χ g = Y.qd.χ g → Tate.act B.model g P = (Y.qd.χ g : ℤ) • P)
    (hY : addOrderOf P = 0)
    (lift : ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime n → 3 < p →
      ∃ T : ReductionModel n δ s, HasLifting C Y T) :
    ∀ t : Fibre B q,
    ∃ (p : ℕ) (_ : Fact p.Prime) (s : Fibre B p)
      (H : Type) (_ : CommGroup H) (D : Prescription GQ H)
      (W : CMWindow n δ ε p D) (n₀ : Shell D)
      (Z : Geometry D δ (fun m => (ε : ℤ) * m.val) s (Level.width n)
        (Int.squarefree_natAbs.mpr (W.pair n₀).fixed) W.fixed)
      (β₀ : Labels (Level.width n)),
      D.frob = frob ∧
      (∀ m : Shell D, m.val.Coprime M ∧ localClass M.primeFactors m₀ m.val) ∧
      (∀ m β, C B δ ((ε : ℤ) * m.val) (Z.Y m β)) ∧
      (Z.Y n₀ β₀).point = Y.point ∧
      (Nat.card t.small).factorization 2 + Level.width n + 1 <
        (addOrderOf (s.red P)).factorization 2 := by
  intro t
  obtain ⟨b,hb,models⟩ := lift
  have hδ := (by decide : 0 < 2).trans h.big
  have hm : 1 < m₀ := by simpa only [abs_mul] using h.other
  have hfree : Squarefree m₀ := by
    simpa only [abs_mul] using (Int.squarefree_natAbs.mpr h.varying)
  have hcop : δ.natAbs.Coprime m₀ := by simpa only [abs_mul] using h.cop
  have hexc : 6*b*n*δ.natAbs*m₀ ≠ 0 := by positivity
  let k := Level.width n
  let u := (Nat.card t.small).factorization 2 + k + 1
  -- Choose the observation prime only after fixing the torsion and orientation bounds.
  obtain ⟨p,hp,hprim,hf,hp',s,hl⟩ :=
    Kummer.exists_prime_of_proportion
      ((genus_detection Y.qD Y.qd P (h.imag.trans (by decide : (-4:ℤ) < 0)) hP hY u).excluding hexc).proportion
  have : Fact p.Prime := hp'
  simp only [Nat.coprime_mul_iff_right] at hprim
  obtain ⟨⟨⟨⟨h6,hb'⟩,hn'⟩,hpδ⟩,hpm⟩ := hprim
  have hp3 : 3 < p := by
    by_contra! hk
    have := hp.two_le
    interval_cases p <;> norm_num at h6
  have hdiv : ¬ (p:ℤ) ∣ δ * ((ε:ℤ) * m₀) := by
    rw [Int.natCast_dvd, Int.natAbs_mul, abs_mul]
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mpr ⟨hpδ,hpm⟩)
  have hi := Y.qD.mul_at_frob Y.qd hp s.odd hdiv
  rw [hf] at hi
  obtain ⟨T,hT⟩ := models p s hb' hn' hp3
  have hmp : m₀.Coprime (M * δ.natAbs * p) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_mul_iff_right.mpr ⟨hc,hcop.symm⟩,hpm.symm⟩
  obtain ⟨R⟩ := ExtendedClass.exists_of_seed hM h8 hδ hp
    (hp.odd_of_ne_two s.odd) hm hfree hmp
  obtain ⟨D,hfrob,hR,ha⟩ := R.arithmetic
  have W := window h hN R hi.symm D hR ha
  let n₀ : Shell D := ⟨m₀,(ha _).mpr R.seed_allowed,hfree⟩
  -- Convert unordered lifts to signed theta data, keeping the original point
  -- at one orientation of the seed.
  obtain ⟨ρ,hρ,hρ'⟩ := exists_basis s.field (W.nonsquare n₀.property.1)
  let a : TangentBasis p s.field := ⟨by omega,ρ,hρ,hρ'⟩
  obtain ⟨Y',hC',hcm,β₀,hseed⟩ := hT.choose_points W a n₀ rfl hC
  let Z : Geometry D δ (fun m => (ε : ℤ) * m.val) s k
      (Int.squarefree_natAbs.mpr (W.pair n₀).fixed) W.fixed :=
    { m := Level.moduli n p
      W := T.shell W a
      index := fun _ => Equiv.refl _
      hr := fun _ _ => rfl
      L := T.lattices W a n₀
      S := T.sign D
      compatible := by
        intro m i x j j' heq
        change j = j' at heq
        subst j'
        exact SignData.Isometric.same rfl rfl
      Y := Y'
      cm := fun m β => (hcm m β).some }
  refine ⟨p, hp', s, _, inferInstance, D, W, n₀, Z, β₀, hfrob, ?_, hC', hseed, hl⟩
  exact fun m => ⟨R.coprime_M ((ha _).mp m.property.1),
    R.local_of_allowed ((ha _).mp m.property.1)⟩

/-- The geometric argument in isolation. We use only one class point
and lifting for that particular point. No auxiliary curves or analytic
rank data occur. The representation input is supplied in Verified. -/
theorem from_seed (hnf : NewformInput embedding)
    {C : CMCollection} {B : ShortCurve} {n M m₀ : ℕ} {δ : ℤ} {ε : ℤˣ}
    (hn : n ≠ 0) (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : n.primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (h : HeegnerPair n δ ((ε : ℤ) * m₀))
    (Y : ClassPoint B δ ((ε : ℤ) * m₀))
    (hC : C B δ ((ε : ℤ) * m₀) Y) (hY : addOrderOf Y.point = 0)
    (lift : ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime n → 3 < p →
      ∃ T : ReductionModel n δ s, HasLifting C Y T) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors m₀ r ∧
      HeegnerPair n δ ((ε : ℤ) * r) ∧
      ∃ X : ClassPoint B δ ((ε : ℤ) * r), C B δ ((ε : ℤ) * r) X ∧ addOrderOf X.point = 0 := by
  obtain ⟨q,hq,⟨t⟩⟩ := Fibre.some_fibre B
  obtain ⟨p,hp,s,H,hH,D,W,n₀,Z,β₀,hfrob,hloc,hC',hseed,hl⟩ :=
    find_window hn hM h8 hN hc h Y hC Y.point Y.eigen hY lift t
  have h2 := dvd_trans (by decide : 2 ∣ 8) W.eight
  have primes := Z.prime_points h.modD t hnf hfrob h2 n₀ β₀ (by rwa [hseed])
  apply primes.mono
  rintro r _ ⟨hr,β,hβ⟩
  exact ⟨(hloc ⟨r,hr⟩).1, (hloc ⟨r,hr⟩).2, W.pair ⟨r,hr⟩,
    Z.Y ⟨r,hr⟩ β,hC' ⟨r,hr⟩ β,hβ⟩

end PrimeTwists.SeedWindow
