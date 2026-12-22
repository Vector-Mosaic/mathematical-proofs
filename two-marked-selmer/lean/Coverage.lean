import Mathlib

/-!
## Congruence exhaustion by local witnesses

For an ordered quadruple of integers, each of two local tests is to hold
somewhere, at different primes.  The tests are allowed to be arbitrary
subsets of residue quadruples.  Local lower bounds, rather than the
limiting densities, suffice.  All the moduli below are fixed before any
height limit is taken.
-/

noncomputable section

namespace TwoMarked.Coverage

abbrev Quad (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

/-- Coordinatewise reduction. Only used with a target modulus dividing the source. -/
def project {n : ℕ} (d : ℕ) (x : Quad n) : Quad d :=
  (x.1.cast, x.2.1.cast, x.2.2.1.cast, x.2.2.2.cast)

theorem project_int {n d : ℕ} (h : d ∣ n) (a b r s : ℤ) :
    project (n := n) d ((a : ZMod n), (b : ZMod n), (r : ZMod n), (s : ZMod n)) =
      ((a : ZMod d), (b : ZMod d), (r : ZMod d), (s : ZMod d)) := by
  simp only [project, ZMod.cast_intCast h]

private theorem cast_trans {n m k : ℕ} (h : m ∣ n) (hk : k ∣ m) (x : ZMod n) :
    ((x.cast : ZMod m).cast : ZMod k) = x.cast := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [ZMod.cast_intCast h, ZMod.cast_intCast hk, ZMod.cast_intCast (hk.trans h)]

theorem project_project {n m k : ℕ} (h : m ∣ n) (hk : k ∣ m) (x : Quad n) :
    project k (project m x) = project k x := by
  simp only [project, cast_trans h hk]

private theorem crt_cast {m n : ℕ} (h : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.chineseRemainder h x = (x.cast, x.cast) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.cast_intCast (Nat.dvd_mul_right m n),
    ZMod.cast_intCast (Nat.dvd_mul_left n m)]
  rfl

/-- The ordinary CRT on four labelled coordinates, in the order a,b,r,s. -/
def crt {m n : ℕ} (h : m.Coprime n) : Quad (m*n) ≃ Quad m × Quad n where
  toFun x := (project m x, project n x)
  invFun z :=
    let f := (ZMod.chineseRemainder h).symm
    (f (z.1.1, z.2.1), f (z.1.2.1, z.2.2.1), f (z.1.2.2.1, z.2.2.2.1),
      f (z.1.2.2.2, z.2.2.2.2))
  left_inv := by
    rintro ⟨a,b,r,s⟩
    simp only [project, ← crt_cast h, RingEquiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨a,b,r,s⟩,⟨x,y,z,t⟩⟩
    have hf (u : ZMod m) (v : ZMod n) :
        (((ZMod.chineseRemainder h).symm (u,v)).cast : ZMod m) = u ∧
        (((ZMod.chineseRemainder h).symm (u,v)).cast : ZMod n) = v := by
      have h₁ := (ZMod.chineseRemainder h).apply_symm_apply (u,v)
      rw [crt_cast h] at h₁
      exact Prod.mk.inj h₁
    simp only [project, (hf _ _).1, (hf _ _).2]

def combine {m n : ℕ} (h : m.Coprime n) (U : Finset (Quad m)) (V : Finset (Quad n)) :
    Finset (Quad (m*n)) :=
  (U ×ˢ V).map (crt h).symm.toEmbedding

theorem mem_combine {m n : ℕ} {h : m.Coprime n} {U : Finset (Quad m)} {V : Finset (Quad n)}
    {x : Quad (m*n)} :
    x ∈ combine h U V ↔ project m x ∈ U ∧ project n x ∈ V := by
  rw [combine, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]
  rfl

theorem card_quad (n : ℕ) [NeZero n] : Fintype.card (Quad n) = n^4 := by
  simp only [Quad, Fintype.card_prod, ZMod.card]
  ring

theorem card_le {n : ℕ} [NeZero n] (s : Finset (Quad n)) : s.card ≤ n^4 :=
  (s.card_le_univ).trans_eq (card_quad n)

def density {n : ℕ} (s : Finset (Quad n)) : ℝ := s.card / (n : ℝ)^4

theorem density_nonneg {n : ℕ} (s : Finset (Quad n)) : 0 ≤ density s := by
  unfold density
  positivity

theorem density_combine {m n : ℕ} (h : m.Coprime n) (U : Finset (Quad m)) (V : Finset (Quad n)) :
    density (combine h U V) = density U * density V := by
  simp only [density, combine, Finset.card_map, Finset.card_product, Nat.cast_mul,
    mul_pow, div_mul_div_comm]

theorem density_compl {n : ℕ} [NeZero n] (s : Finset (Quad n)) :
    density sᶜ = 1 - density s := by
  have hn0 : 0 < n := NeZero.pos n
  have hn : (n : ℝ)^4 ≠ 0 := by positivity
  have hs : (s.card : ℝ) + sᶜ.card = (n : ℝ)^4 := by
    exact_mod_cast (Finset.card_add_card_compl s).trans (card_quad n)
  rw [eq_sub_iff_add_eq, density, density, ← add_div, add_comm, hs, div_self hn]

theorem density_le_one {n : ℕ} [NeZero n] (s : Finset (Quad n)) : density s ≤ 1 := by
  rw [← sub_nonneg, ← density_compl]
  exact density_nonneg _

/-- A block gives a lower bound on the chance of at least one witness.
Avoiding a prescribed modulus keeps the blocks independent of earlier tests. -/
theorem block (A : (p : ℕ) → Finset (Quad p)) (L D : ℕ) (hD : 0 < D)
    (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ p > L, Nat.Prime p → 1 - density (A p) ≤ c) (m : ℕ) :
    ∃ (M : ℕ) (_ : NeZero M) (s : Finset (Quad M)), D.Coprime M ∧
      (∀ x ∈ s, ∃ p : ℕ, p.Prime ∧ L < p ∧ p ∣ M ∧ project p x ∈ A p) ∧
      1 - density s ≤ c^m := by
  induction m with
  | zero =>
    refine ⟨1, inferInstance, ∅, by simp, by simp, ?_⟩
    simp [density]
  | succ m ih =>
    obtain ⟨n, hn, s, hs, hw, hd⟩ := ih
    have hn' : 0 < n := NeZero.pos n
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (L + D + n + 1)
    have hL : L < p := by omega
    have hpn : n.Coprime p := by
      exact (hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd hn' h
        omega)).symm
    have hpD : D.Coprime p := by
      exact (hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd hD h
        omega)).symm
    let : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨n*p, inferInstance, (combine hpn sᶜ (A p)ᶜ)ᶜ, hs.mul_right hpD, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_compl, mem_combine, Finset.mem_compl, Finset.mem_compl] at hx
      by_cases hi : project n x ∈ s
      · obtain ⟨q,hq,hqL,hqn,hqa⟩ := hw _ hi
        rw [project_project (Nat.dvd_mul_right n p) hqn] at hqa
        exact ⟨q, hq, hqL, hqn.trans (Nat.dvd_mul_right _ _), hqa⟩
      · exact ⟨p, hp, hL, Nat.dvd_mul_left _ _, by_contra (fun hn' => hx ⟨hi,hn'⟩)⟩
    · rw [density_compl, sub_sub_cancel, density_combine, pow_succ]
      refine mul_le_mul ?_ ?_ (density_nonneg _) (pow_nonneg hc m)
      · rwa [density_compl]
      · rw [density_compl]
        exact hA p hL hp

/-- A local count can be stated in natural numbers. -/
theorem local_loss {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (s : Finset (Quad n)) (h : n^4 ≤ k * s.card) :
    1 - density s ≤ ((k : ℝ)-1)/k := by
  have h' : (n:ℝ)^4 ≤ (k:ℝ)*s.card := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold density
  field_simp
  linarith


/-- Both tests hold at distinct primes.  The new modulus can be kept
coprime to a fixed original modulus, even when that modulus is composite. -/
theorem coverage_avoiding (A B : (p : ℕ) → Finset (Quad p)) (L : ℕ)
    (hA : ∀ p > L, Nat.Prime p → p^4 ≤ 32 * (A p).card)
    (hB : ∀ p > L, Nat.Prime p → p^4 ≤ 6 * (B p).card)
    (m D : ℕ) (hD : 0 < D) :
    ∃ (M : ℕ) (_ : NeZero M) (G : Finset (Quad M)), D.Coprime M ∧
      (∀ x ∈ G, ∃ q ℓ : ℕ, q.Prime ∧ ℓ.Prime ∧ L < q ∧ L < ℓ ∧
        q ≠ ℓ ∧ q ∣ M ∧ ℓ ∣ M ∧ project q x ∈ A q ∧ project ℓ x ∈ B ℓ) ∧
      G.card ≤ M^4 ∧
      1 - (G.card : ℝ) / (M:ℝ)^4 ≤ (31/32:ℝ)^m + (5/6:ℝ)^m := by
  have ha : ∀ p > L, Nat.Prime p → 1 - density (A p) ≤ 31/32 := by
    intro p hpl hp
    have h := local_loss hp.pos (k := 32) (by decide) (A p) (hA p hpl hp)
    norm_num at h ⊢
    exact h
  have hb : ∀ p > L, Nat.Prime p → 1 - density (B p) ≤ 5/6 := by
    intro p hpl hp
    have h := local_loss hp.pos (k := 6) (by decide) (B p) (hB p hpl hp)
    norm_num at h ⊢
    exact h
  obtain ⟨n, hn, s, hsn, hsa, hsl⟩ := block A L D hD _ (by norm_num) ha m
  obtain ⟨k, hk, t, htk, htb, htl⟩ :=
    block B L (D*n) (Nat.mul_pos hD (NeZero.pos n)) _ (by norm_num) hb m
  obtain ⟨hdk,hnk⟩ := Nat.coprime_mul_iff_left.mp htk
  refine ⟨n*k, inferInstance, combine hnk s t, hsn.mul_right hdk, ?_, card_le _, ?_⟩
  · intro x hx
    obtain ⟨hs,ht⟩ := mem_combine.mp hx
    obtain ⟨q,hq,hqL,hqn,hqa⟩ := hsa _ hs
    obtain ⟨ℓ,hℓ,hℓL,hℓk,hℓb⟩ := htb _ ht
    have hne : q ≠ ℓ := by
      rintro rfl
      exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hnk hqn hℓk)
    rw [project_project (Nat.dvd_mul_right n k) hqn] at hqa
    rw [project_project (Nat.dvd_mul_left k n) hℓk] at hℓb
    exact ⟨q,ℓ,hq,hℓ,hqL,hℓL,hne,hqn.trans (Nat.dvd_mul_right _ _),
      hℓk.trans (Nat.dvd_mul_left _ _), hqa, hℓb⟩
  · change 1 - density (combine hnk s t) ≤ _
    rw [density_combine]
    have h := mul_nonneg (sub_nonneg.mpr (density_le_one s))
      (sub_nonneg.mpr (density_le_one t))
    linarith

/-- The finite mass estimate for the unrestricted family. -/
theorem coverage (A B : (p : ℕ) → Finset (Quad p)) (L : ℕ)
    (hA : ∀ p > L, Nat.Prime p → p^4 ≤ 32 * (A p).card)
    (hB : ∀ p > L, Nat.Prime p → p^4 ≤ 6 * (B p).card) (m : ℕ) :
    ∃ (M : ℕ) (_ : NeZero M) (G : Finset (Quad M)),
      (∀ x ∈ G, ∃ q ℓ : ℕ, q.Prime ∧ ℓ.Prime ∧ L < q ∧ L < ℓ ∧
        q ≠ ℓ ∧ q ∣ M ∧ ℓ ∣ M ∧ project q x ∈ A q ∧ project ℓ x ∈ B ℓ) ∧
      G.card ≤ M^4 ∧
      1 - (G.card : ℝ) / (M:ℝ)^4 ≤ (31/32:ℝ)^m + (5/6:ℝ)^m := by
  obtain ⟨M,hM,G,_,h⟩ := coverage_avoiding A B L hA hB m 1 Nat.one_pos
  exact ⟨M,hM,G,h⟩


/-- Relative version for a nonempty fixed union of residue classes U.
The denominator counts every lift of those classes to the larger modulus,
not just the successful lifts. The first constraint may mix primes in U. -/
theorem coverage_inside (A B : (p : ℕ) → Finset (Quad p)) (L : ℕ)
    (hA : ∀ p > L, Nat.Prime p → p^4 ≤ 32 * (A p).card)
    (hB : ∀ p > L, Nat.Prime p → p^4 ≤ 6 * (B p).card)
    {D : ℕ} [NeZero D] (U : Finset (Quad D)) (hU : U.Nonempty) (m : ℕ) :
    ∃ (M : ℕ) (_ : NeZero M) (G : Finset (Quad (D*M))), D.Coprime M ∧
      (∀ x ∈ G, project D x ∈ U ∧
        ∃ q ℓ : ℕ, q.Prime ∧ ℓ.Prime ∧ L < q ∧ L < ℓ ∧
        q ≠ ℓ ∧ q ∣ M ∧ ℓ ∣ M ∧ project q x ∈ A q ∧ project ℓ x ∈ B ℓ) ∧
      G.card ≤ U.card * M^4 ∧
      1 - (G.card : ℝ) / ((U.card : ℝ) * (M:ℝ)^4) ≤ (31/32:ℝ)^m + (5/6:ℝ)^m := by
  obtain ⟨M,hM,s,h,hg,hc,he⟩ := coverage_avoiding A B L hA hB m D (NeZero.pos D)
  refine ⟨M,hM,combine h U s,h,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hu,hs⟩ := mem_combine.mp hx
    obtain ⟨q,ℓ,hq,hℓ,hqL,hℓL,hne,hqm,hℓm,hqa,hℓb⟩ := hg _ hs
    rw [project_project (Nat.dvd_mul_left _ _) hqm] at hqa
    rw [project_project (Nat.dvd_mul_left _ _) hℓm] at hℓb
    exact ⟨hu,q,ℓ,hq,hℓ,hqL,hℓL,hne,hqm,hℓm,hqa,hℓb⟩
  · rw [combine, Finset.card_map, Finset.card_product]
    exact Nat.mul_le_mul_left _ hc
  · have hu : (U.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hU
    rw [combine, Finset.card_map, Finset.card_product, Nat.cast_mul, mul_div_mul_left _ _ hu]
    exact he

end TwoMarked.Coverage

#print axioms TwoMarked.Coverage.coverage
#print axioms TwoMarked.Coverage.coverage_inside
