import QRFirst
import QRCycle

/-!
# Transfer of the double derivative

When the first rotation vanishes, each coset contributes an initial segment
in the second direction. Reduction makes that segment constant term by term.
The trace relation then permits replacing the length of the segment by its
signed residue, which introduces the character in the first derivative sum.
-/

noncomputable section
namespace PrimeTwists.Descent

open scoped Classical WeierstrassCurve

private theorem move_sign {A : Type} [AddCommGroup A] {n m l : ℕ} [NeZero n]
    {X : A} (hn : n = m * l) (hx : m • X = 0) (u : ℤˣ) (a : ZMod n) :
    ((u : ℤ) • a).val • X = a.val • ((u : ℤ) • X) := by
  have hy : m • ((u : ℤ) • X) = 0 := by rw [smul_comm, hx, smul_zero]
  have hs := signed_residue_smul hn hy u a
  rw [← mul_smul (u : ℤ) (u : ℤ), ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul] at hs
  exact hs

private theorem distribute_sign {A : Type} [AddCommGroup A] (u : ℤ) (l : ℕ) (d : ℤ)
    (x y : A) : u • (l • x - d • y) = l • u • x - d • u • y := by
  rw [zsmul_sub, smul_comm u l, smul_comm u d]

private theorem beta_trace {A : Type} [AddCommGroup A] {n r : ℕ} [NeZero n] [NeZero r]
    (α : ZMod n → A) (β : ZMod n → ZMod r → A) {a : ℤ}
    (h : ∀ i, (∑ j, β i j) = a • α i) :
    (∑ j, Cycle.beta (fun i => β i j)) = a • Cycle.beta α := by
  unfold Cycle.beta
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  dsimp only
  rw [h, smul_comm]

section
variable {E : ShortCurve} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (t : Fibre E q) (H : Subgroup GQ) [H.Normal]
  (χ : GQ →* ℤˣ)
  (δ : H →* Multiplicative (ZMod (p+1))) (ε : H →* Multiplicative (ZMod (q+1)))

private theorem rotation_one {r : ℕ} [Fact r.Prime]
    {ζ : H →* Multiplicative (ZMod (r+1))}
    (hζ : Rotation H χ r ζ) (u : GQ ⧸ H) (h : H) (hh : ζ h = 1) :
    ζ (transferConj H u h) = 1 := by
  change (ζ (transferConj H u h)).toAdd = 0
  exact (hζ.2.1 u.out h).trans (by rw [hh, toAdd_one, smul_zero])

omit [Fact p.Prime] in
private theorem double_term (hε : Rotation H χ q ε)
    (α : ZMod (p+1) → Tate.Points E.model)
    (β : ZMod (p+1) → ZMod (q+1) → Tate.Points E.model)
    (hsum : ∀ i, (∑ j, β i j) = fibreTrace t • α i)
    (hred : ∀ (g : GQ) i j, t.red (Tate.act E.model g (β i j)) =
      t.F (t.red (Tate.act E.model g (α i))))
    {m l : ℕ} {d : ℤ} (hq : q + 1 = m * l) (ht : fibreTrace t = (m : ℤ) * d)
    (u : GQ ⧸ H) (h : H) :
    t.red (Tate.act E.model u.out (Cycle.f ε l d
      (fun j => Cycle.beta (fun i => β i j)) (Cycle.beta α) (transferConj H u h))) =
    (ε h).toAdd.val • ((χ u.out : ℤ) •
      (l • t.F (t.red (Tate.act E.model u.out (Cycle.beta α))) -
        d • t.red (Tate.act E.model u.out (Cycle.beta α)))) := by
  have hterm (j : ZMod (q+1)) :
      t.red (Tate.act E.model u.out (Cycle.beta (fun i => β i j))) =
      t.F (t.red (Tate.act E.model u.out (Cycle.beta α))) := by
    simp only [Cycle.beta, map_sum, map_nsmul, hred]
  have htrace : (q + 1) • t.F (t.red (Tate.act E.model u.out (Cycle.beta α))) =
      fibreTrace t • t.red (Tate.act E.model u.out (Cycle.beta α)) := by
    have he := congrArg (fun X => t.red (Tate.act E.model u.out X)) (beta_trace α β hsum)
    simpa only [map_sum, map_zsmul, hterm, Finset.sum_const, Finset.card_univ,
      ZMod.card] using he
  have hs : (ε (transferConj H u h)).toAdd = (χ u.out : ℤ) • (ε h).toAdd :=
    hε.2.1 u.out h
  rw [Cycle.f_apply, map_sum, map_sum, hs]
  simp only [map_sub, map_nsmul, map_zsmul, hterm, Finset.sum_const, Finset.card_range]
  exact move_sign hq (derivative_torsion hq ht htrace) (χ u.out) (ε h).toAdd

variable [Fintype (GQ ⧸ H)]

/-- Sum the signed coefficients only after replacing the signed residue
representatives in each coset. -/
private theorem double_reduction (hδ : Rotation H χ p δ) (hε : Rotation H χ q ε)
    (α : ZMod (p+1) → Tate.Points E.model)
    (β : ZMod (p+1) → ZMod (q+1) → Tate.Points E.model)
    (hsum : ∀ i, (∑ j, β i j) = fibreTrace t • α i)
    (hred : ∀ (g : GQ) i j, t.red (Tate.act E.model g (β i j)) =
      t.F (t.red (Tate.act E.model g (α i))))
    {m l : ℕ} {d : ℤ} (hq : q + 1 = m * l) (ht : fibreTrace t = (m : ℤ) * d)
    (f : H → Tate.Points E.model)
    (hf : ∀ h : H, δ h = 1 → f h =
      Cycle.f ε l d (fun j => Cycle.beta (fun i => β i j)) (Cycle.beta α) h)
    (h : H) (hh : δ h = 1) :
    t.red (∑ u : GQ ⧸ H, Tate.act E.model u.out (f (transferConj H u h))) =
      (ε h).toAdd.val • (l • t.F (t.red (firstSum H χ α)) - d • t.red (firstSum H χ α)) := by
  rw [map_sum, firstSum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [hf _ (rotation_one H χ hδ u h hh),
    double_term t H χ ε hε α β hsum hred hq ht u h,
    map_zsmul, map_zsmul]
  exact congrArg (fun P => (ε h).toAdd.val • P) (distribute_sign _ _ _ _ _)

end

/-- The double derivative transfers with ordinary Galois action. Its reduction
along the kernel of the first rotation involves the signed first derivative. -/
theorem double_derived_cocycle {E : ShortCurve} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (s : Fibre E p) (t : Fibre E q) (H : Subgroup GQ) [H.Normal] [Fintype (GQ ⧸ H)]
    (ho : IsOpen (H : Set GQ)) (χ : GQ →* ℤˣ)
    (δ : H →* Multiplicative (ZMod (p+1))) (ε : H →* Multiplicative (ZMod (q+1)))
    (hδ : Rotation H χ p δ) (hε : Rotation H χ q ε)
    (Y : Tate.Points E.model) (hY : ∀ g : GQ, Tate.act E.model g Y = Y)
    (α : ZMod (p+1) → Tate.Points E.model) (hrow : RowAt s δ Y α)
    (hgrid : GridAt s t δ ε Y α)
    {m k l : ℕ} {b d : ℤ}
    (hp : p + 1 = m * k) (hs : fibreTrace s = (m : ℤ) * b)
    (hq : q + 1 = m * l) (ht : fibreTrace t = (m : ℤ) * d) :
    ∃ (w : GQ → Tate.Points E.model) (B : Tate.Points E.model),
      IsLocallyConstant w ∧
      (∀ x y, w (x * y) = w x + Tate.act E.model x (w y)) ∧
      (∀ x, m • w x = Tate.act E.model x B - B) ∧
      (∀ h : H, δ h = 1 → ε h = 1 → w h = 0) ∧
      (∀ h : H, δ h = 1 → t.red (w h) =
        (ε h).toAdd.val • (l • t.F (t.red (firstSum H χ α)) - d • t.red (firstSum H χ α))) := by
  obtain ⟨γ, β, hγ, hβ, h₁, hsum, hred⟩ := hgrid
  obtain ⟨f, X, hfl, hfc, hfm, hf⟩ := grid_cocycle δ ε ((plainAction E).comp H.subtype)
    m k l (fibreTrace s) (fibreTrace t) b d Y α γ β hδ.1 hε.1 hp hq hs ht
    (fun g => hY g) hrow.1 hrow.2.1 hγ.1 hγ.2.1 hβ h₁ hsum
  obtain ⟨w,B,hl,hc,hm,hw⟩ := transfer_cocycle H ho (plainAction E) f hfl hfc m X hfm
  refine ⟨w,B,hl,hc,hm,?_,?_⟩
  · intro h hd he
    rw [hw]
    apply Finset.sum_eq_zero
    intro u _
    rw [hf _ (rotation_one H χ hδ u h hd), Cycle.f_zero (rotation_one H χ hε u h he),
      map_zero]
  · intro h hd
    rw [hw]
    exact double_reduction t H χ δ ε hδ hε α β hsum hred hq ht f hf h hd

#print axioms double_derived_cocycle

end PrimeTwists.Descent
