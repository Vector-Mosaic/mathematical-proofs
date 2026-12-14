module

public import Mathlib
public import PrimeTwists.Clopen

@[expose] public section

/-!
# The two-primary Kummer detector

The main results are `Action.inertClass` and `detectingSeed`. The former
selects one open finite-index class and proves its order bound. The latter
combines biquadratic descent and inert reduction for either rational twist.

The construction `TwistData.ofDivisionTower` starts from compatible geometric
torsion bases, the degree bound on the division-point orbit, and reduction at
good primes. It constructs the integral cocycle and proves its continuity.
The determinant input can be supplied by `determinant_from_pairings`.

The arithmetic inputs are explicit hypotheses. Their instantiation for
elliptic curves, the Kummer degree theorem and the Chebotarev density theorem
are outside this module.
-/

noncomputable section

namespace PrimeTwists.Kummer

open Matrix

abbrev T := Fin 2 → ℤ_[2]
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ_[2]
abbrev V (j : ℕ) := Fin 2 → ZMod (2 ^ j)
abbrev MatMod (j : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod (2 ^ j))

/-- Any nonzero row over the 2-adic integers is a nonzero multiple
of a row with an entry equal to one. -/
theorem primitiveFactor {r : T} (hr : r ≠ 0) :
    ∃ (a : ℤ_[2]) (l : T) (i : Fin 2), a ≠ 0 ∧ l i = 1 ∧ r = a • l := by
  have aux (i : Fin 2) (hi : ∀ k, r i ∣ r k) :
      ∃ (a : ℤ_[2]) (l : T) (i : Fin 2), a ≠ 0 ∧ l i = 1 ∧ r = a • l := by
    choose l hl using hi
    have hn : r i ≠ 0 := by
      intro he
      apply hr
      funext k
      simpa only [he, zero_mul, Pi.zero_apply] using hl k
    refine ⟨r i, l, i, hn, mul_left_cancel₀ hn ?_, funext hl⟩
    rw [mul_one, ← hl i]
  rcases ValuationRing.dvd_total (r 0) (r 1) with h | h
  · apply aux 0
    intro k
    fin_cases k
    · exact dvd_refl _
    · exact h
  · apply aux 1
    intro k
    fin_cases k
    · exact h
    · exact dvd_refl _

/-- A nonzero row of 1 + C is invariant. Removing its common factor
gives a primitive invariant row, including for involutions that do not
split integrally into their eigenspaces. -/
theorem primitiveRow (C : Mat) (hsq : C * C = 1) (hd : C.det = -1) :
    ∃ (l : T) (i : Fin 2), l i = 1 ∧ l ᵥ* C = l := by
  have hn : C + 1 ≠ 0 := by
    intro h
    have he : C = -1 := eq_neg_of_add_eq_zero_left h
    rw [he, det_neg, det_one, Fintype.card_fin] at hd
    norm_num at hd
  have he : ∃ i, (C + 1).row i ≠ 0 := by
    by_contra! h
    apply hn
    apply Matrix.ext
    intro i j
    exact congrFun (h i) j
  obtain ⟨i, hi⟩ := he
  obtain ⟨a, l, k, ha, hk, hl⟩ := primitiveFactor hi
  refine ⟨l, k, hk, ?_⟩
  have hw : (C + 1) * C = C + 1 := by rw [add_mul, hsq, one_mul, add_comm]
  have hm := congrArg (fun M : Mat => M.row i) hw
  change ((C + 1) * C).row i = (C + 1).row i at hm
  rw [row_mul_eq_vecMul_row, hl, smul_vecMul] at hm
  funext k
  exact mul_left_cancel₀ ha (congrFun hm k)

/-- Reduction of integral row or column coordinates at level j. -/
def red (j : ℕ) : T →+ V j where
  toFun v := PadicInt.toZModPow j ∘ v
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ _ _

def redMat (j : ℕ) : Mat →+* MatMod j := (PadicInt.toZModPow j).mapMatrix

theorem red_mulVec (j : ℕ) (M : Mat) (x : T) :
    red j (M *ᵥ x) = redMat j M *ᵥ red j x := by
  funext i
  exact (PadicInt.toZModPow j).map_dotProduct (M i) x

theorem red_vecMul (j : ℕ) (x : T) (M : Mat) :
    red j (x ᵥ* M) = red j x ᵥ* redMat j M := by
  funext i
  exact (PadicInt.toZModPow j).map_dotProduct x (M.col i)

theorem red_dot (j : ℕ) (x y : T) :
    red j x ⬝ᵥ red j y = PadicInt.toZModPow j (x ⬝ᵥ y) :=
  ((PadicInt.toZModPow j).map_dotProduct x y).symm

section Pairing

variable {R : Type*} [CommRing R]

private theorem alternating_coordinates (B : LinearMap.BilinForm R (Fin 2 → R))
    (ha : B.IsAlt) (x y : Fin 2 → R) :
    B x y = (x 0 * y 1 - x 1 * y 0) * B (Pi.single 0 1) (Pi.single 1 1) := by
  let e₀ : Fin 2 → R := Pi.single 0 1
  let e₁ : Fin 2 → R := Pi.single 1 1
  have he (v : Fin 2 → R) : v = v 0 • e₀ + v 1 • e₁ := by
    funext i
    fin_cases i <;> simp [e₀, e₁]
  conv_lhs => rw [he x, he y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ha e₀, ha e₁, ← ha.neg_eq e₀ e₁]
  change _ = _ * B e₀ e₁
  ring

/-- A matrix reversing a perfect alternating pairing on a free plane has
determinant -1, including over nonreduced coefficient rings. -/
theorem det_of_reversing_pairing (M : Matrix (Fin 2) (Fin 2) R)
    (B : LinearMap.BilinForm R (Fin 2 → R)) (ha : B.IsAlt)
    (hp : ∃ x y, B x y = 1)
    (hr : ∀ x y, B (M *ᵥ x) (M *ᵥ y) = -B x y) : M.det = -1 := by
  obtain ⟨x, y, hxy⟩ := hp
  have h : B (M *ᵥ x) (M *ᵥ y) = M.det * B x y := by
    rw [alternating_coordinates B ha, alternating_coordinates B ha x y, det_fin_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hr, hxy, mul_one] at h
  exact h.symm

/-- Complex conjugation inverts the Weil pairing. In exponent coordinates
this is an alternating form with a pair of value one at each level. -/
theorem determinant_from_pairings (M : Mat)
    (h : ∀ j, ∃ B : LinearMap.BilinForm (ZMod (2 ^ j)) (V j),
      B.IsAlt ∧ (∃ x y, B x y = 1) ∧
      ∀ x y, B (redMat j M *ᵥ x) (redMat j M *ᵥ y) = -B x y) :
    M.det = -1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  obtain ⟨B, ha, hp, hr⟩ := h j
  rw [RingHom.map_det, map_neg, map_one]
  exact det_of_reversing_pairing (redMat j M) B ha hp hr

end Pairing

variable {G : Type*} [Group G]

/-- Rank-two representation and integral translation cocycle. -/
structure Action (G : Type*) [Group G] where
  ρ : G →* Mat
  z : G → T
  cocycle : ∀ g h, z (g * h) = z g + ρ g *ᵥ z h

namespace Action

variable (A : Action G)

@[simp] theorem z_one : A.z 1 = 0 := by
  have h := A.cocycle 1 1
  rw [one_mul, map_one, one_mulVec] at h
  exact (add_left_cancel (show A.z 1 + A.z 1 = A.z 1 + 0 by rw [add_zero]; exact h.symm))

/-- This conclusion uses the torsion-free integral module before reducing. -/
theorem row_cocycle_zero {c : G} (hc : c * c = 1) {l : T}
    (hl : l ᵥ* A.ρ c = l) : l ⬝ᵥ A.z c = 0 := by
  have h := congrArg (fun x => l ⬝ᵥ x) (A.cocycle c c)
  change l ⬝ᵥ A.z (c * c) = l ⬝ᵥ (A.z c + A.ρ c *ᵥ A.z c) at h
  rw [hc, A.z_one, dotProduct_zero, dotProduct_add, dotProduct_mulVec, hl,
    ← two_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

def linear (j : ℕ) : G →* MatMod j := (redMat j).toMonoidHom.comp A.ρ

def trans (j : ℕ) (g : G) : V j := red j (A.z g)

@[simp] theorem trans_one (j : ℕ) : A.trans j 1 = 0 := by
  rw [trans, A.z_one, map_zero]

theorem trans_mul (j : ℕ) (g h : G) :
    A.trans j (g * h) = A.trans j g + A.linear j g *ᵥ A.trans j h := by
  unfold trans
  rw [A.cocycle, map_add, red_mulVec]
  rfl

/-- Image of the translations on the kernel of the linear action.
This group has order equal to the Kummer degree in the arithmetic application. -/
def translations (j : ℕ) : AddSubgroup (V j) where
  carrier := {v | ∃ g, A.linear j g = 1 ∧ A.trans j g = v}
  zero_mem' := ⟨1, map_one _, A.trans_one j⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, by rw [map_mul, hg, hh, one_mul],
      by rw [A.trans_mul, hg, one_mulVec]⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g⁻¹, ?_, ?_⟩
    · have h := map_mul (A.linear j) g g⁻¹
      rw [mul_inv_cancel, map_one, hg, one_mul] at h
      exact h.symm
    · have h := A.trans_mul j g g⁻¹
      rw [mul_inv_cancel, A.trans_one, hg, one_mulVec] at h
      exact eq_neg_of_add_eq_zero_right h.symm

/-- The bounded-index input alone, for the full kernel of the linear part.
No assumption on the restriction to the quadratic extension is needed. -/
def BoundedIndex : Prop := ∃ B : ℕ, ∀ j, (A.translations j).index ≤ B

/-- Convert a bound in degree form into the group-theoretic input.
The proof uses the order of the full kernel image, with no independence
hypothesis on its intersection with a quadratic field. -/
theorem boundedIndex_of_degree {B : ℕ} (hB : B ≠ 0)
    (hd : ∀ j, (2 ^ j) ^ 2 / Nat.card (A.translations j) ∣ B) :
    A.BoundedIndex := by
  refine ⟨B, fun j => Nat.le_of_dvd (Nat.pos_of_ne_zero hB) ?_⟩
  have hcard : Nat.card (V j) = (2 ^ j) ^ 2 := by
    unfold V
    rw [Nat.card_pi]
    simp
  have h := hd j
  rw [← hcard, ← (A.translations j).index_mul_card, Nat.mul_div_cancel _ Nat.card_pos] at h
  exact h

/-- The affine action on the division fibre, translated by a compatible
division point of the multiple n • R. -/
def affine (j n : ℕ) (g : G) (x : V j) : V j :=
  A.linear j g *ᵥ x + n • A.trans j g

@[simp] theorem affine_one (j n : ℕ) (x : V j) : A.affine j n 1 x = x := by
  rw [affine, map_one, one_mulVec, A.trans_one, smul_zero, add_zero]

theorem affine_mul (j n : ℕ) (g h : G) (x : V j) :
    A.affine j n (g * h) x = A.affine j n g (A.affine j n h x) := by
  unfold affine
  rw [map_mul, A.trans_mul, mulVec_add, mulVec_smul, mulVec_mulVec, smul_add]
  abel

/-- The quadratic character and the action on the division fibre together
factor through an explicit finite image. -/
def finiteAction (χ : G →* ℤˣ) (j n : ℕ) :
    G →* ℤˣ × Equiv.Perm (V j) where
  toFun g := (χ g, {
    toFun := A.affine j n g
    invFun := A.affine j n g⁻¹
    left_inv := fun x => by rw [← A.affine_mul, inv_mul_cancel, A.affine_one]
    right_inv := fun x => by rw [← A.affine_mul, mul_inv_cancel, A.affine_one] })
  map_one' := Prod.ext (map_one χ) (Equiv.ext (A.affine_one j n))
  map_mul' g h := Prod.ext (map_mul χ g h) (Equiv.ext (A.affine_mul j n g h))

/-- The index bounds the multiple of a prescribed vector that is attained.
Squaring the witness kills its quadratic character. -/
theorem translation_in_kernel (χ : G →* ℤˣ) (j : ℕ) (v : V j) :
    ∃ σ, χ σ = 1 ∧ A.linear j σ = 1 ∧
      A.trans j σ = (2 * (A.translations j).index) • v := by
  obtain ⟨g, hg, ht⟩ := (A.translations j).nsmul_index_mem v
  refine ⟨g * g, by rw [map_mul, Int.units_mul_self], by rw [map_mul, hg, one_mul], ?_⟩
  rw [A.trans_mul, hg, one_mulVec, ht, mul_smul, two_smul]

/-- The row contradiction is a calculation in Z/(2^j). In particular it
does not reduce a potentially even translation modulo two. -/
theorem obstruction {j n m : ℕ} {g : G} {l : V j}
    (hl : l ᵥ* A.linear j g = l) (ht : l ⬝ᵥ A.trans j g = (m : ZMod (2 ^ j)))
    (hpos : 0 < n * m) (hsmall : n * m < 2 ^ j) :
    ∀ x, A.affine j n g x ≠ x := by
  intro x hx
  have h := congrArg (fun y => l ⬝ᵥ y) hx
  change l ⬝ᵥ (A.linear j g *ᵥ x + n • A.trans j g) = l ⬝ᵥ x at h
  rw [dotProduct_add, dotProduct_mulVec, hl, dotProduct_smul, ht,
    nsmul_eq_mul, ← Nat.cast_mul] at h
  have hm : ((n * m : ℕ) : ZMod (2 ^ j)) = 0 :=
    add_left_cancel (by rw [add_zero]; exact h)
  exact (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd hpos
    ((ZMod.natCast_eq_zero_iff _ _).mp hm))

/-- In the manuscript's sign convention the obstruction says that the
translation does not belong to the image of the linear part minus one. -/
theorem obstruction_iff (j n : ℕ) (g : G) :
    (∀ x, A.affine j n g x ≠ x) ↔
      n • A.trans j g ∉ Set.range (fun y => A.linear j g *ᵥ y - y) := by
  constructor
  · rintro h ⟨y, hy⟩
    apply h (-y)
    change A.linear j g *ᵥ y - y = n • A.trans j g at hy
    rw [affine, mulVec_neg, ← hy]
    abel
  · intro h x hx
    apply h
    refine ⟨-x, ?_⟩
    calc
      A.linear j g *ᵥ (-x) - -x = -(A.linear j g *ᵥ x) + x := by
        rw [mulVec_neg, sub_neg_eq_add]
      _ = -(A.linear j g *ᵥ x) + A.affine j n g x := by rw [hx]
      _ = _ := by rw [affine]; abel

/-- Select one element nontrivial on the quadratic field and fixed-point
free on the division fibre of n • R. The proof uses the actual index at
level j, so neither the index nor its odd part needs to stabilize. -/
theorem find_element (χ : G →* ℤˣ) {c : G} (hc : c * c = 1) (hχ : χ c = -1)
    (hd : (A.ρ c).det = -1) (hbound : A.BoundedIndex) {n : ℕ} (hn : 0 < n) :
    ∃ j g, χ g = -1 ∧ ∀ x, A.affine j n g x ≠ x := by
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨l, i, hi, hl⟩ := primitiveRow (A.ρ c) (by rw [← map_mul, hc, map_one]) hd
  let j := (Nat.log 2 (n * (2 * B))).succ
  let d := (A.translations j).index
  have hdpos : 0 < d := AddSubgroup.index_pos
  have hs : n * (2 * d) < 2 ^ j :=
    lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (hB j)))
      (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  obtain ⟨σ, hσχ, hσ, ht⟩ := A.translation_in_kernel χ j (Pi.single i 1)
  have hr : red j l ᵥ* A.linear j c = red j l := by
    change red j l ᵥ* redMat j (A.ρ c) = red j l
    rw [← red_vecMul, hl]
  have hz : red j l ⬝ᵥ A.trans j c = 0 := by
    rw [trans, red_dot, A.row_cocycle_zero hc hl, map_zero]
  refine ⟨j, c * σ, by rw [map_mul, hχ, hσχ, mul_one], ?_⟩
  apply A.obstruction (l := red j l) (m := 2 * d) _ _ (by positivity) hs
  · rw [map_mul, hσ, mul_one, hr]
  · rw [A.trans_mul, dotProduct_add, hz, zero_add, dotProduct_mulVec, hr, ht,
      dotProduct_smul, dotProduct_single_one]
    have hei : red j l i = 1 := by
      change PadicInt.toZModPow j (l i) = 1
      rw [hi, map_one]
    rw [hei, Nat.smul_one_eq_cast]

/-- The finite quotient is the actual image. Thus every conjugate in the
quotient retains the inertness and fixed-point properties. -/
theorem detector (χ : G →* ℤˣ) {c : G} (hc : c * c = 1) (hχ : χ c = -1)
    (hd : (A.ρ c).det = -1) (hbound : A.BoundedIndex) (u : ℕ) :
    ∃ (j : ℕ) (g : G), ∀ h : G,
      IsConj (A.finiteAction χ j (2 ^ u) g) (A.finiteAction χ j (2 ^ u) h) →
        χ h = -1 ∧ ∀ x, A.affine j (2 ^ u) h x ≠ x := by
  obtain ⟨j, g, hgχ, hg⟩ := A.find_element χ hc hχ hd hbound
    (n := 2 ^ u) (by positivity)
  let F := A.finiteAction χ j (2 ^ u)
  refine ⟨j, g, ?_⟩
  intro h hconj
  obtain ⟨a, ha⟩ := isConj_iff.mp hconj
  have ha' : a * F g = F h * a := by rw [← ha, inv_mul_cancel_right]
  constructor
  · have e : a.1 * χ g = χ h * a.1 := congrArg Prod.fst ha'
    rw [mul_comm] at e
    exact (mul_right_cancel e).symm.trans hgχ
  · intro x hx
    obtain ⟨y, rfl⟩ := a.2.surjective x
    have e : a.2 (A.affine j (2 ^ u) g y) = A.affine j (2 ^ u) h (a.2 y) :=
      congrArg (fun f => f.2 y) ha'
    exact hg y (a.2.injective (e.trans hx))

end Action

section Division

variable {P : Type*} [AddCommGroup P]

/-- Bézout produces division inside the cyclic subgroup generated by x. -/
theorem divide_coprime {a m : ℕ} (h : Nat.Coprime a m) (x : P) (hx : m • x = 0) :
    ∃ y : P, a • y = x := by
  refine ⟨Nat.gcdA a m • x, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab a m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  have e := congrArg (fun n : ℤ => n • x) hb
  change (1 : ℤ) • x =
    ((a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m) • x at e
  rw [one_smul, add_smul, mul_comm (m : ℤ), mul_zsmul, mul_zsmul,
    natCast_zsmul, natCast_zsmul, hx, smul_zero, add_zero] at e
  exact e.symm

/-- Failure of 2^j-divisibility of the indicated multiple forces an extra
factor of two in the order of R. -/
theorem order_from_nondivision [Finite P] (R : P) (u j : ℕ)
    (h : ¬∃ y : P, (2 ^ j : ℕ) • y = (2 ^ u : ℕ) • R) :
    2 ^ (u + 1) ∣ addOrderOf R := by
  let d := addOrderOf R
  let t := d.factorization 2
  let m := d / 2 ^ t
  have hd : d ≠ 0 := (addOrderOf_pos R).ne'
  by_contra hn
  have ht : t ≤ u := Nat.lt_succ_iff.mp (lt_of_not_ge
    (mt (Nat.prime_two.pow_dvd_iff_le_factorization hd).mpr hn))
  have hc : Nat.Coprime (2 ^ j) m := (Nat.coprime_ordCompl Nat.prime_two hd).pow_left j
  apply h
  apply divide_coprime hc
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm]
  calc
    addOrderOf R = 2 ^ t * m := (Nat.ordProj_mul_ordCompl_eq_self d 2).symm
    _ ∣ 2 ^ u * m := mul_dvd_mul_right (pow_dvd_pow 2 ht) m

end Division

namespace Action

variable (A : Action G)

/-- Specialization data at a good odd prime, for a Frobenius lift g.
P models the rational group over the residue field and L the geometric
group. The torsion coordinates cover the kernel of multiplication by 2^j.
The final two identities record specialization of the linear action and
the Kummer difference at a chosen division point, respectively. -/
structure Specialization (j : ℕ) (g : G) {P : Type*} [AddCommGroup P] (R : P)
    (L : Type*) [AddCommGroup L] where
  emb : P →+ L
  inj : Function.Injective emb
  frob : L ≃+ L
  rational : ∀ x, frob (emb x) = emb x
  tors : V j →+ L
  faithful : Function.Injective tors
  kernel : ∀ x : L, (2 ^ j : ℕ) • x = 0 → ∃ v, tors v = x
  point : L
  division : (2 ^ j : ℕ) • point = emb R
  linear : ∀ v, frob (tors v) = tors (A.linear j g *ᵥ v)
  difference : frob point = point + tors (A.trans j g)

variable {A} {j : ℕ} {g : G} {P L : Type*} [AddCommGroup P] [AddCommGroup L]
    {R : P}

/-- A rational division point would translate to an affine fixed point. -/
theorem Specialization.fixed_of_division (S : A.Specialization j g R L) (n : ℕ)
    {y : P} (hy : (2 ^ j : ℕ) • y = n • R) :
    ∃ v, A.affine j n g v = v := by
  have hker : (2 ^ j : ℕ) • (S.emb y - n • S.point) = 0 := by
    rw [smul_sub, smul_comm (2 ^ j : ℕ) n, S.division, ← map_nsmul, hy, map_nsmul,
      sub_self]
  obtain ⟨v, hv⟩ := S.kernel _ hker
  have he : S.emb y = n • S.point + S.tors v := by rw [hv]; abel
  have hf := S.rational y
  rw [he, map_add, map_nsmul, S.difference, S.linear, smul_add] at hf
  refine ⟨v, S.faithful ?_⟩
  rw [affine, map_add, map_nsmul]
  apply add_left_cancel (a := n • S.point)
  rw [← hf]
  abel

theorem Specialization.order (S : A.Specialization j g R L) [Finite P] (u : ℕ)
    (hn : ∀ x, A.affine j (2 ^ u) g x ≠ x) :
    2 ^ (u + 1) ∣ addOrderOf R := by
  apply order_from_nondivision R u j
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := S.fixed_of_division _ hy
  exact hn x hx

end Action

section Descent

variable {B : Type*} [AddCommGroup B]

/-- Two torsion combinations would make twice the seed torsion. -/
theorem nontorsion_combination {Y : B} (hY : addOrderOf Y = 0) (Z : B) :
    addOrderOf (Y + Z) = 0 ∨ addOrderOf (Y - Z) = 0 := by
  by_contra! h
  let n := addOrderOf (Y + Z) * addOrderOf (Y - Z)
  have hn : 0 < n := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  have hp : n • (Y + Z) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hm : n • (Y - Z) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  apply addOrderOf_eq_zero_iff'.mp hY (n * 2) (by positivity)
  rw [mul_smul, two_smul, show Y + Y = (Y + Z) + (Y - Z) by abel,
    smul_add, hp, hm, add_zero]

/-- Biquadratic descent before applying the arithmetic twist isomorphism.
The plus choice is fixed by σ and the minus choice is negated by σ.
Both choices are anti-invariant under ι. -/
theorem descent {Y : B} (hY : addOrderOf Y = 0) (σ ι : B ≃+ B)
    (hs : σ (σ Y) = Y) (hi : ι Y = -Y) (hcomm : ι (σ Y) = σ (ι Y)) :
    ∃ P : B, addOrderOf P = 0 ∧ ι P = -P ∧
      ((P = Y + σ Y ∧ σ P = P) ∨ (P = Y - σ Y ∧ σ P = -P)) := by
  rcases nontorsion_combination hY (σ Y) with hp | hm
  · refine ⟨Y + σ Y, hp, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [map_add, hcomm, hi, map_neg]; abel
    · rw [map_add, hs, add_comm]
  · refine ⟨Y - σ Y, hm, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [map_sub, hcomm, hi, map_neg]; abel
    · rw [map_sub, hs]; abel

/-- An inert Frobenius is either σ or ισ. The reduction of σY is therefore
the Frobenius image of the reduced seed, up to sign. -/
theorem reduction_sign {H : Type*} [AddCommGroup H]
    (redB : B →+ H) (fr : H →+ H) (Y : B) (σ ι : B ≃+ B)
    (hi : ι Y = -Y) (hcomm : ι (σ Y) = σ (ι Y))
    (hf : fr (redB Y) = redB (σ Y) ∨ fr (redB Y) = redB (ι (σ Y))) :
    redB (σ Y) = fr (redB Y) ∨ redB (σ Y) = -fr (redB Y) := by
  rcases hf with hf | hf
  · exact Or.inl hf.symm
  · right
    rw [hf, hcomm, hi, map_neg, map_neg, neg_neg]

variable {P : Type*} [AddCommGroup P]

/-- The twist isomorphism need only give an injection on the reduced
rational subgroup. Either combination has order dividing that of the seed. -/
theorem combination_order_dvd (emb : P →+ B) (hinj : Function.Injective emb)
    (fr : B →+ B) {Y Z : B} {R : P}
    (hz : Z = fr Y ∨ Z = -fr Y) (hr : emb R = Y + Z ∨ emb R = Y - Z) :
    addOrderOf R ∣ addOrderOf Y := by
  have hy := addOrderOf_nsmul_eq_zero Y
  have hf : addOrderOf Y • fr Y = 0 := by rw [← map_nsmul, hy, map_zero]
  have hZ : addOrderOf Y • Z = 0 := by
    rcases hz with rfl | rfl
    · exact hf
    · rw [smul_neg, hf, neg_zero]
  rw [← addOrderOf_injective emb hinj R, addOrderOf_dvd_iff_nsmul_eq_zero]
  rcases hr with hr | hr
  · rw [hr, smul_add, hy, hZ, add_zero]
  · rw [hr, smul_sub, hy, hZ, sub_zero]

/-- Section 3's strict valuation bound at the actual reduced seed. -/
theorem largeSeed [Finite B] (τ k : ℕ)
    (emb : P →+ B) (hinj : Function.Injective emb)
    (fr : B →+ B) {Y Z : B} {R : P}
    (hz : Z = fr Y ∨ Z = -fr Y) (hr : emb R = Y + Z ∨ emb R = Y - Z)
    (hR : 2 ^ (τ + k + 1 + 1) ∣ addOrderOf R) :
    τ + k + 1 < (addOrderOf Y).factorization 2 := by
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (addOrderOf_pos Y).ne').mp
    (dvd_trans hR (combination_order_dvd emb hinj fr hz hr))

end Descent

section Torsion

variable {B H : Type*} [AddCommGroup B] [AddCommGroup H] [Finite H]

/-- Only elements killed by a power of two need inject into the fixed
finite reduction group H. For biquadratic fields one may take H = B(F_{q²}). -/
theorem torsion_cutoff (r : B →+ H)
    (hinj : ∀ x : B, ∀ n : ℕ, (2 ^ n : ℕ) • x = 0 → r x = 0 → x = 0)
    {Y : B} (hY : addOrderOf Y ≠ 0) :
    (addOrderOf Y).factorization 2 ≤ (Nat.card H).factorization 2 := by
  let d := addOrderOf Y
  let t := d.factorization 2
  let m := d / 2 ^ t
  have hm : 0 < m := Nat.ordCompl_pos 2 hY
  have he : 2 ^ t * m = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have ht : (2 ^ t : ℕ) • (m • Y) = 0 := by
    rw [← mul_smul, he]
    exact addOrderOf_nsmul_eq_zero Y
  have hmul : Nat.card H • (m • Y) = 0 := by
    apply hinj _ t
    · rw [smul_comm, ht, smul_zero]
    · rw [map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact addOrderOf_dvd_natCard _
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hmul
  apply (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
  have hh : 2 ^ t * m ∣ Nat.card H * m := he.symm ▸ hmul
  exact (mul_dvd_mul_iff_right hm.ne').mp hh

/-- A 2-power projection of a torsion point is killed by the cutoff.
The point to project is the full class sum. -/
theorem projected_torsion {a τ : ℕ} (φ : B →+ ZMod (2 ^ a))
    {Y : B} (hY : addOrderOf Y ≠ 0) (ht : (addOrderOf Y).factorization 2 ≤ τ) :
    (2 ^ τ : ℕ) • φ Y = 0 := by
  let d := addOrderOf Y
  let t := d.factorization 2
  let m := d / 2 ^ t
  have h : m • ((2 ^ τ : ℕ) • Y) = 0 := by
    rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm]
    calc
      addOrderOf Y = 2 ^ t * m := (Nat.ordProj_mul_ordCompl_eq_self d 2).symm
      _ ∣ 2 ^ τ * m := mul_dvd_mul_right (pow_dvd_pow 2 ht) m
  have hc : Nat.Coprime (2 ^ a) m := (Nat.coprime_ordCompl Nat.prime_two hY).pow_left a
  obtain ⟨x, hx⟩ := divide_coprime hc _ h
  rw [← map_nsmul, ← hx, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- A cyclic residue Galois group arising as a quotient of a decomposition
group of exponent two has order dividing two, also in the ramified case. -/
theorem residue_degree_dvd_two {D Q : Type*} [Group D] [Group Q] [Finite Q]
    [IsCyclic Q] (h : ∀ d : D, d ^ 2 = 1) (q : D →* Q) (hs : Function.Surjective q) :
    Nat.card Q ∣ 2 := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Q)
  obtain ⟨d, rfl⟩ := hs x
  rw [← hx, orderOf_dvd_iff_pow_eq_one, ← map_pow, h, map_one]

/-- At a failed squarefree index, every oriented sum equal up to sign
to the reduction of a torsion point passes the same uniform cutoff. -/
theorem failure_projection {P : Type*} [AddCommGroup P] {a : ℕ}
    (fixed : B →+ H)
    (hinj : ∀ x : B, ∀ n : ℕ, (2 ^ n : ℕ) • x = 0 → fixed x = 0 → x = 0)
    (reduce : B →+ P) (φ : P →+ ZMod (2 ^ a))
    {Y : B} (hY : addOrderOf Y ≠ 0) {Z : P} (hz : Z = reduce Y ∨ Z = -reduce Y) :
    (2 ^ (Nat.card H).factorization 2 : ℕ) • φ Z = 0 := by
  have h := projected_torsion (φ.comp reduce) hY (torsion_cutoff fixed hinj hY)
  rw [AddMonoidHom.comp_apply] at h
  rcases hz with rfl | rfl
  · exact h
  · rw [map_neg, smul_neg, h, neg_zero]

end Torsion

section Continuity

open Filter Topology

variable [TopologicalSpace G]

/-- An integral 2-adic coordinate is locally constant modulo 2^j. -/
theorem locally_constant {X : Type*} [TopologicalSpace X] (j : ℕ) (x : X)
    {f : X → ℤ_[2]} (hf : Continuous f) :
    ∀ᶠ g in 𝓝 x, PadicInt.toZModPow j (f g) = PadicInt.toZModPow j (f x) := by
  let π : ℤ_[2] →+* ZMod (2 ^ j) := PadicInt.toZModPow j
  have hk : IsOpen (RingHom.ker π : Set ℤ_[2]) := by
    apply IsLocalRing.isOpen_iff_finite_quotient.mpr
    exact (RingHom.quotientKerEquivRange π).toEquiv.finite_iff.mpr inferInstance
  have hop : IsOpen {g | f g - f x ∈ RingHom.ker π} :=
    hk.preimage (hf.sub continuous_const)
  filter_upwards [hop.mem_nhds (x := x) (by simp)] with g hg
  change π (f g - f x) = 0 at hg
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hg)

namespace Action

variable (A : Action G)

/-- Openness follows from continuity of the original representation and
cocycle, with no extra hypothesis about the chosen finite quotient. -/
theorem open_kernel [IsTopologicalGroup G] (χ : G →* ℤˣ)
    (hχ : Continuous χ) (hρ : Continuous A.ρ) (hz : Continuous A.z) (j n : ℕ) :
    IsOpen ((A.finiteAction χ j n).ker : Set G) := by
  have hm : ∀ᶠ g in 𝓝 (1 : G), A.linear j g = 1 := by
    have ht : ∀ᶠ g in 𝓝 (1 : G), ∀ i k, A.linear j g i k = A.linear j 1 i k :=
      eventually_all.mpr fun i => eventually_all.mpr fun k =>
        locally_constant j 1 (hρ.matrix_elem i k)
    filter_upwards [ht] with g hg
    exact (Matrix.ext hg).trans (map_one _)
  have ht : ∀ᶠ g in 𝓝 (1 : G), A.trans j g = 0 := by
    have hv : ∀ᶠ g in 𝓝 (1 : G), ∀ i, A.trans j g i = A.trans j 1 i :=
      eventually_all.mpr fun i => locally_constant j 1 ((continuous_apply i).comp hz)
    filter_upwards [hv] with g hg
    exact (funext hg).trans (A.trans_one j)
  have hu : ∀ᶠ g in 𝓝 (1 : G), χ g = 1 :=
    ((isOpen_discrete ({1} : Set ℤˣ)).preimage hχ).mem_nhds (x := 1) (map_one χ)
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  filter_upwards [hu, hm, ht] with g h1 h2 h3
  apply MonoidHom.mem_ker.mpr
  refine Prod.ext h1 (Equiv.ext ?_)
  intro x
  change A.affine j n g x = x
  rw [affine, h2, h3, one_mulVec, smul_zero, add_zero]

end Action

end Continuity

section Tower

open Filter Topology

/-- Surjectivity onto the finite torsion coordinates via integer representatives. -/
theorem surjective_red (j : ℕ) : Function.Surjective (red j) := by
  intro v
  refine ⟨fun i => ((v i).val : ℤ_[2]), ?_⟩
  funext i
  change PadicInt.toZModPow j ((v i).val : ℤ_[2]) = v i
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem continuous_red (j : ℕ) : Continuous (red j) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  exact (locally_constant j x (continuous_apply i)).mono fun _ h => h.symm

/-- Congruences of arbitrarily high precision characterize continuity. -/
theorem continuous_of_congruences {X : Type*} [TopologicalSpace X] {f : X → ℤ_[2]}
    (h : ∀ x j, ∀ᶠ y in 𝓝 x, PadicInt.toZModPow j (f y) = PadicInt.toZModPow j (f x)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [h x j] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hj
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hy

/-- Surjectivity of doubling on geometric points lets us choose an entire
compatible division tower of any point. -/
theorem compatible_points {C : Type*} [AddCommGroup C] (R : C)
    (h : ∀ x : C, ∃ y : C, (2 : ℕ) • y = x) :
    ∃ point : ℕ → C, (∀ j, (2 ^ j : ℕ) • point j = R) ∧
      ∀ j, (2 : ℕ) • point (j + 1) = point j := by
  choose half hh using h
  let point : ℕ → C := Nat.rec R (fun _ x => half x)
  have hs (j : ℕ) : (2 : ℕ) • point (j + 1) = point j := hh (point j)
  refine ⟨point, ?_, hs⟩
  intro j
  induction j with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ j ih => rw [pow_succ, mul_smul, hs, ih]

/-- Compatible division points for a rational point and compatible bases
of the geometric torsion groups. This presentation avoids assuming a
Kummer cocycle, even at the integral level. -/
structure DivisionTower (G : Type*) [Group G] (C : Type*) [AddCommGroup C] where
  act : G → C ≃+ C
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  ρ : G →* Mat
  tors : ∀ j, V j →+ C
  faithful : ∀ j, Function.Injective (tors j)
  kernel : ∀ j (x : C), (2 ^ j : ℕ) • x = 0 ↔ ∃ v, tors j v = x
  compatible : ∀ j (v : T), 2 • tors (j + 1) (red (j + 1) v) = tors j (red j v)
  equivariant : ∀ j g v, act g (tors j v) = tors j (redMat j (ρ g) *ᵥ v)
  R : C
  rational : ∀ g, act g R = R
  point : ℕ → C
  division : ∀ j, (2 ^ j : ℕ) • point j = R
  coherent : ∀ j, 2 • point (j + 1) = point j

namespace DivisionTower

variable {C : Type*} [AddCommGroup C] (D : DivisionTower G C)

/-- The inverse limit exists by compactness. The congruence fibres are
nested nonempty closed subsets of the integral Tate module. -/
theorem exists_translation (g : G) :
    ∃ v : T, ∀ j, D.tors j (red j v) = D.act g (D.point j) - D.point j := by
  let s : ℕ → Set T := fun j => {v | D.tors j (red j v) = D.act g (D.point j) - D.point j}
  have hne : ∀ j, (s j).Nonempty := by
    intro j
    have hk : (2 ^ j : ℕ) • (D.act g (D.point j) - D.point j) = 0 := by
      rw [smul_sub, ← map_nsmul, D.division, D.rational, sub_self]
    obtain ⟨v, hv⟩ := (D.kernel j _).mp hk
    obtain ⟨x, hx⟩ := surjective_red j v
    exact ⟨x, by change D.tors j (red j x) = _; rw [hx, hv]⟩
  have hclosed : ∀ j, IsClosed (s j) := by
    intro j
    obtain ⟨v, hv⟩ := hne j
    have he : s j = {x | red j x = red j v} := by
      ext x
      change D.tors j (red j x) = D.act g (D.point j) - D.point j ↔ red j x = red j v
      change D.tors j (red j v) = D.act g (D.point j) - D.point j at hv
      rw [← hv, (D.faithful j).eq_iff]
    rw [he]
    exact isClosed_eq (continuous_red j) continuous_const
  have hn : ∀ j, s (j + 1) ⊆ s j := by
    intro j v hv
    change D.tors (j + 1) (red (j + 1) v) = D.act g (D.point (j + 1)) - D.point (j + 1) at hv
    change D.tors j (red j v) = D.act g (D.point j) - D.point j
    rw [← D.compatible j v, hv, smul_sub, ← map_nsmul, D.coherent]
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hn hne (hclosed 0).isCompact hclosed
  exact ⟨v, Set.mem_iInter.mp hv⟩

def z (g : G) : T := Classical.choose (D.exists_translation g)

theorem z_spec (g : G) (j : ℕ) :
    D.tors j (red j (D.z g)) = D.act g (D.point j) - D.point j :=
  Classical.choose_spec (D.exists_translation g) j

/-- The compatible finite-level differences uniquely determine the
integral translation. -/
theorem separate {v w : T} (h : ∀ j, D.tors j (red j v) = D.tors j (red j w)) :
    v = w := by
  funext i
  exact PadicInt.ext_of_toZModPow.mp fun j => congrFun (D.faithful j (h j)) i

/-- The cocycle identity follows by telescoping differences. -/
def action : Action G where
  ρ := D.ρ
  z := D.z
  cocycle g h := by
    apply D.separate
    intro j
    rw [map_add, red_mulVec, map_add, ← D.equivariant, D.z_spec, D.z_spec, D.z_spec,
      D.act_mul, map_sub]
    abel

/-- The relevant orbit is over the field of the full torsion, before
adjoining the extra quadratic field. -/
def divisionOrbit (j : ℕ) : Set C :=
  {y | ∃ g : G, (∀ x : C, (2 ^ j : ℕ) • x = 0 → D.act g x = x) ∧ D.act g (D.point j) = y}

theorem trivial_on_torsion (g : G) (j : ℕ) :
    D.action.linear j g = 1 ↔ ∀ x : C, (2 ^ j : ℕ) • x = 0 → D.act g x = x := by
  change redMat j (D.ρ g) = 1 ↔ _
  constructor
  · intro h x hx
    obtain ⟨v, rfl⟩ := (D.kernel j x).mp hx
    rw [D.equivariant, h, one_mulVec]
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec]
    apply D.faithful j
    rw [← D.equivariant]
    exact h _ ((D.kernel j _).mpr ⟨_, rfl⟩)

theorem translation_card (j : ℕ) :
    Nat.card (D.action.translations j) = Nat.card (D.divisionOrbit j) := by
  let f := fun v : V j => D.tors j v + D.point j
  have hf : Function.Injective f := fun _ _ h => D.faithful j (add_right_cancel h)
  have he : f '' (D.action.translations j : Set (V j)) = D.divisionOrbit j := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨g, (D.trivial_on_torsion g j).mp hg, ?_⟩
      change D.act g (D.point j) = D.tors j (red j (D.z g)) + D.point j
      rw [D.z_spec, sub_add_cancel]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨D.action.trans j g, ⟨g, (D.trivial_on_torsion g j).mpr hg, rfl⟩, ?_⟩
      change D.tors j (red j (D.z g)) + D.point j = D.act g (D.point j)
      rw [D.z_spec, sub_add_cancel]
  rw [← he, Nat.card_image_of_injective hf]
  rfl

/-- A continuous action on individual algebraic points supplied with the
discrete topology. -/
def LocallyConstant [TopologicalSpace G] : Prop :=
  ∀ g : G, ∀ x : C, ∀ᶠ h in 𝓝 g, D.act h x = D.act g x

theorem continuous_z [TopologicalSpace G] (hc : D.LocallyConstant) :
    Continuous D.action.z := by
  apply continuous_pi
  intro i
  apply continuous_of_congruences
  intro g j
  filter_upwards [hc g (D.point j)] with h hh
  have e : red j (D.z h) = red j (D.z g) := by
    apply D.faithful j
    rw [D.z_spec, D.z_spec, hh]
  exact congrFun e i

theorem continuous_ρ [TopologicalSpace G] (hc : D.LocallyConstant) :
    Continuous D.action.ρ := by
  apply continuous_matrix
  intro i k
  apply continuous_of_congruences
  intro g j
  filter_upwards [hc g (D.tors j (Pi.single k 1))] with h hh
  rw [D.equivariant, D.equivariant, mulVec_single_one, mulVec_single_one] at hh
  exact congrFun (D.faithful j hh) i

/-- The geometric specialization input at one prime. Here r is a reduction
map from geometric points in characteristic zero. Its restrictions to the
2-power torsion groups are bijective. -/
structure GoodReduction (g : G) {P : Type*} [AddCommGroup P] (Rbar : P)
    (L : Type*) [AddCommGroup L] where
  r : C →+ L
  emb : P →+ L
  inj : Function.Injective emb
  frob : L ≃+ L
  rational : ∀ x, frob (emb x) = emb x
  point : r D.R = emb Rbar
  equivariant : ∀ x, frob (r x) = r (D.act g x)
  injective_torsion : ∀ j (x : C), (2 ^ j : ℕ) • x = 0 → r x = 0 → x = 0
  surjective_torsion : ∀ j (y : L), (2 ^ j : ℕ) • y = 0 →
    ∃ x : C, (2 ^ j : ℕ) • x = 0 ∧ r x = y

variable {D} {g : G} {P L : Type*} [AddCommGroup P] [AddCommGroup L] {Rbar : P}

/-- Reduction at good odd primes transports the actual chosen division
point to the affine action used in the fixed-point test. -/
def GoodReduction.specialization (S : D.GoodReduction g Rbar L) (j : ℕ) :
    D.action.Specialization j g Rbar L where
  emb := S.emb
  inj := S.inj
  frob := S.frob
  rational := S.rational
  tors := S.r.comp (D.tors j)
  faithful := by
    intro v w h
    apply D.faithful j
    apply sub_eq_zero.mp
    apply S.injective_torsion j
    · apply (D.kernel j _).mpr
      exact ⟨v - w, map_sub _ _ _⟩
    · rw [map_sub, sub_eq_zero]
      exact h
  kernel := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := S.surjective_torsion j y hy
    obtain ⟨v, rfl⟩ := (D.kernel j x).mp hx
    exact ⟨v, hxy⟩
  point := S.r (D.point j)
  division := by rw [← map_nsmul, D.division, S.point]
  linear := by
    intro v
    rw [AddMonoidHom.comp_apply, S.equivariant, D.equivariant]
    rfl
  difference := by
    change S.frob (S.r (D.point j)) =
      S.r (D.point j) + S.r (D.tors j (red j (D.z g)))
    rw [S.equivariant, D.z_spec, map_sub]
    abel

end DivisionTower

end Tower

section Primes

open Filter

/-- Frobenius class in a quotient by N, with the fixed bad factors removed. -/
def primeClass (frob : ℕ → G) (M : ℕ) (N : Subgroup G) (g : G) (p : ℕ) : Prop :=
  Nat.Coprime p M ∧ ∃ h : G, (h * g * h⁻¹)⁻¹ * frob p ∈ N

/-- The arithmetic Chebotarev input for the group and chosen Frobenius lifts.
The conclusion concerns arbitrary open normal subgroups, independently of
the curve, the cocycle and the desired order. -/
def Chebotarev [TopologicalSpace G] (frob : ℕ → G) (M : ℕ) : Prop :=
  ∀ (N : Subgroup G) (_ : N.Normal), IsOpen (N : Set G) → N.FiniteIndex →
    ∀ g : G, PrimeProportion (primeClass frob M N g)

theorem exists_prime_of_proportion {P : ℕ → Prop} (hp : PrimeProportion P) :
    ∃ p, Nat.Prime p ∧ P p := by
  classical
  obtain ⟨c, hc, hev⟩ := hp
  obtain ⟨n, hn, hn'⟩ :=
    (hev.and (Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0))).exists
  have hp' : 0 < primeCount P n := by
    have hr : 0 < (primeCount P n : ℝ) :=
      lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hn')) hn
    exact Nat.cast_pos.mp hr
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hp'
  obtain ⟨hpn, hP⟩ := Finset.mem_filter.mp hp
  exact ⟨p, Nat.prime_of_mem_primesLE hpn, hP⟩

namespace Action

variable (A : Action G) [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →* ℤˣ) {c : G} (hc : c * c = 1) (hcχ : χ c = -1)
    (hd : (A.ρ c).det = -1) (hb : A.BoundedIndex)
    (hχ : Continuous χ) (hρ : Continuous A.ρ) (hz : Continuous A.z)
    {frob : ℕ → G} {M : ℕ} (cheb : Chebotarev frob M)
    {P L : ℕ → Type*} [∀ p, AddCommGroup (P p)] [∀ p, Finite (P p)]
    [∀ p, AddCommGroup (L p)] (R : ∀ p, P p)
    (spec : ∀ p, Nat.Prime p → Nat.Coprime p M → ∀ j,
      Nonempty (A.Specialization j (frob p) (R p) (L p)))

include hc hcχ hd hb hχ hρ hz cheb spec in
/-- A whole class in an open finite quotient gives inert primes with
arbitrarily large 2-primary order at a prescribed reduction. -/
theorem inertClass (u : ℕ) :
    ∃ (N : Subgroup G) (_ : N.Normal) (g : G), IsOpen (N : Set G) ∧ N.FiniteIndex ∧
      PrimeProportion (primeClass frob M N g) ∧
      ∀ p, Nat.Prime p → primeClass frob M N g p →
        χ (frob p) = -1 ∧ 2 ^ (u + 1) ∣ addOrderOf (R p) := by
  obtain ⟨j, g, hdet⟩ := A.detector χ hc hcχ hd hb u
  let F := A.finiteAction χ j (2 ^ u)
  have ho := A.open_kernel χ hχ hρ hz j (2 ^ u)
  have hf : F.ker.FiniteIndex := Subgroup.finiteIndex_ker F
  refine ⟨F.ker, inferInstance, g, ho, hf, cheb F.ker inferInstance ho hf g, ?_⟩
  rintro p hp ⟨hm, a, ha⟩
  have he := MonoidHom.mem_ker.mp ha
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv] at he
  obtain ⟨hi, hn⟩ := hdet (frob p) (isConj_iff.mpr ⟨F a, he⟩)
  obtain ⟨S⟩ := spec p hp hm j
  exact ⟨hi, S.order u hn⟩

include hc hcχ hd hb hχ hρ hz cheb spec in
/-- Choose a detecting prime while avoiding any further finite set. -/
theorem choose_prime (u : ℕ) (excluded : Finset ℕ) :
    ∃ p, Nat.Prime p ∧ Nat.Coprime p M ∧ p ∉ excluded ∧
      χ (frob p) = -1 ∧ 2 ^ (u + 1) ∣ addOrderOf (R p) := by
  obtain ⟨N, _, g, _, _, hclass, hgood⟩ :=
    A.inertClass χ hc hcχ hd hb hχ hρ hz cheb R spec u
  obtain ⟨p, hp, hm, he⟩ := exists_prime_of_proportion (hclass.erase excluded)
  exact ⟨p, hp, hm.1, he, hgood p hp hm⟩

end Action

end Primes

section Seed

variable {B : Type*} [AddCommGroup B]

/-- σ changes the first square root and ι changes both square roots. -/
def biquadratic (σ ι : B ≃+ B) (a b : ℤˣ) (x : B) : B :=
  if a = -1 then (if b = -1 then ι x else σ x)
  else if b = -1 then ι (σ x) else x

theorem biquadratic_inert (σ ι : B ≃+ B) (a b : ℤˣ) (x : B) (h : a * b = -1) :
    biquadratic σ ι a b x = σ x ∨ biquadratic σ ι a b x = ι (σ x) := by
  have hn : (1 : ℤˣ) ≠ -1 := by
    intro he
    have eq := congrArg (fun u : ℤˣ => (u : ℤ)) he
    norm_num at eq
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp [biquadratic, hn] at h ⊢

variable [TopologicalSpace G]
    {H : ℕ → Type*} [∀ p, AddCommGroup (H p)]

/-- Arithmetic input for the rational point on a twist. The degree estimate
is imposed on the full Kummer extension, before any inertness restriction.
The injections identify reductions on that twist with their images over
the quadratic residue extension. No lower bound on a point order is assumed. -/
structure TwistData (c : G) (frob : ℕ → G) (M : ℕ) (redB : ∀ p, B →+ H p)
    (W : B) (P L : ℕ → Type*) [∀ p, AddCommGroup (P p)] [∀ p, AddCommGroup (L p)] where
  A : Action G
  determinant : (A.ρ c).det = -1
  continuous_linear : Continuous A.ρ
  continuous_kummer : Continuous A.z
  degree : ∃ C : ℕ, C ≠ 0 ∧ ∀ j, (2 ^ j) ^ 2 / Nat.card (A.translations j) ∣ C
  R : ∀ p, P p
  specializes : ∀ p, Nat.Prime p → Nat.Coprime p M → ∀ j,
    Nonempty (A.Specialization j (frob p) (R p) (L p))
  reduces : ∀ p, Nat.Prime p → Nat.Coprime p M →
    ∃ emb : P p →+ H p, Function.Injective emb ∧ emb (R p) = redB p W

/-- Build all local action and continuity data from a geometric tower.
The degree hypothesis is now stated directly using the orbit of a division
point under the subgroup fixing every 2^j-torsion point. -/
def TwistData.ofDivisionTower {C : Type*} [AddCommGroup C]
    {c : G} {frob : ℕ → G} {M : ℕ} {redB : ∀ p, B →+ H p} {W : B}
    {P L : ℕ → Type*} [∀ p, AddCommGroup (P p)] [∀ p, AddCommGroup (L p)]
    (D : DivisionTower G C) (hd : (D.ρ c).det = -1) (hc : D.LocallyConstant)
    (hdeg : ∃ m : ℕ, m ≠ 0 ∧ ∀ j, (2 ^ j) ^ 2 / Nat.card (D.divisionOrbit j) ∣ m)
    (R : ∀ p, P p)
    (hgood : ∀ p, Nat.Prime p → Nat.Coprime p M →
      Nonempty (D.GoodReduction (frob p) (R p) (L p)))
    (hred : ∀ p, Nat.Prime p → Nat.Coprime p M →
      ∃ emb : P p →+ H p, Function.Injective emb ∧ emb (R p) = redB p W) :
    TwistData c frob M redB W P L where
  A := D.action
  determinant := hd
  continuous_linear := D.continuous_ρ hc
  continuous_kummer := D.continuous_z hc
  degree := by
    obtain ⟨m, hm, hd'⟩ := hdeg
    refine ⟨m, hm, fun j => ?_⟩
    rw [D.translation_card]
    exact hd' j
  R := R
  specializes p hp hM j := (hgood p hp hM).map fun s => s.specialization j
  reduces := hred

/-- From an anti-invariant nontorsion seed to a positive proportion of
inert primes where its reduction exceeds the requested precision.
P and L can depend on the chosen rational twist. -/
theorem detectingSeed [IsTopologicalGroup G] [∀ p, Finite (H p)]
    {Y : B} (hY : addOrderOf Y = 0) (σ ι : B ≃+ B)
    (hs : σ (σ Y) = Y) (hi : ι Y = -Y) (hcomm : ι (σ Y) = σ (ι Y))
    {c : G} (hc : c * c = 1) (χD χd : G →* ℤˣ)
    (hcχ : (χD * χd) c = -1) (hχ : Continuous (χD * χd))
    {frob : ℕ → G} {M : ℕ} (cheb : Chebotarev frob M)
    (redB : ∀ p, B →+ H p) (fr : ∀ p, H p →+ H p)
    (hFr : ∀ p, Nat.Prime p → Nat.Coprime p M → ∀ x : B,
      fr p (redB p x) = redB p (biquadratic σ ι (χD (frob p)) (χd (frob p)) x))
    {P L : B → ℕ → Type*}
    [∀ w p, AddCommGroup (P w p)] [∀ w p, Finite (P w p)]
    [∀ w p, AddCommGroup (L w p)]
    (tower : ∀ W : B, addOrderOf W = 0 → ι W = -W → (σ W = W ∨ σ W = -W) →
      Nonempty (TwistData c frob M redB W (P W) (L W)))
    (τ k : ℕ) (excluded : Finset ℕ) :
    PrimeProportion fun p => Nat.Prime p ∧ Nat.Coprime p M ∧ p ∉ excluded ∧
      (χD * χd) (frob p) = -1 ∧ τ + k + 1 < (addOrderOf (redB p Y)).factorization 2 := by
  obtain ⟨W, hw, hwι, hwσ⟩ := descent hY σ ι hs hi hcomm
  obtain ⟨D⟩ := tower W hw hwι (hwσ.imp And.right And.right)
  obtain ⟨C, hC, hdeg⟩ := D.degree
  have hb := D.A.boundedIndex_of_degree hC hdeg
  obtain ⟨N, _, g, _, _, hclass, hgood⟩ :=
    D.A.inertClass (χD * χd) hc hcχ D.determinant hb hχ D.continuous_linear
      D.continuous_kummer cheb D.R D.specializes (τ + k + 1)
  apply (hclass.erase excluded).mono
  rintro p hp ⟨hm, he⟩
  obtain ⟨hinert, horder⟩ := hgood p hp hm
  refine ⟨hp, hm.1, he, hinert, ?_⟩
  obtain ⟨emb, hinj, hred⟩ := D.reduces p hp hm.1
  have hf : fr p (redB p Y) = redB p (σ Y) ∨
      fr p (redB p Y) = redB p (ι (σ Y)) := by
    rw [hFr p hp hm.1]
    exact (biquadratic_inert σ ι _ _ Y hinert).imp
      (congrArg (redB p)) (congrArg (redB p))
  refine largeSeed τ k emb hinj (fr p)
    (reduction_sign (redB p) (fr p) Y σ ι hi hcomm hf) ?_ horder
  rcases hwσ with ⟨hplus, _⟩ | ⟨hminus, _⟩
  · exact Or.inl (by rw [hred, hplus, map_add])
  · exact Or.inr (by rw [hred, hminus, map_sub])

end Seed

#print axioms determinant_from_pairings
#print axioms primitiveRow
#print axioms Action.obstruction_iff
#print axioms Action.detector
#print axioms Action.Specialization.order
#print axioms Action.inertClass
#print axioms Action.choose_prime
#print axioms residue_degree_dvd_two
#print axioms torsion_cutoff
#print axioms failure_projection
#print axioms projected_torsion
#print axioms descent
#print axioms largeSeed
#print axioms compatible_points
#print axioms DivisionTower.exists_translation
#print axioms DivisionTower.translation_card
#print axioms DivisionTower.GoodReduction.specialization
#print axioms TwistData.ofDivisionTower
#print axioms detectingSeed

end PrimeTwists.Kummer

end
