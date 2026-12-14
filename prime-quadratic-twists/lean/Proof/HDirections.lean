import HList

/-!
# Exhaustion of the cyclic kernels and their specialization

The nonzero parts of the listed cyclic subgroups are disjoint and
contain (p+1)(p−1) points in total. Two different directions together
generate all p-torsion. Thus a map with nontrivial kernel on p-torsion
kills exactly one direction or all of them.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

/-- Identify the geometric kernel on the original curve before self base change. -/
theorem projection_kills_iff (W : WeierstrassCurve K) [W.IsElliptic]
    (U : W.toAffine.Point) (h : addOrderOf U = p) (X : W.toAffine.Point) :
    (projection W U h).toPointHom X = 0 ↔ X ∈ AddSubgroup.zmultiples U := by
  let := cyclic_finite W U h
  rw [← mem_ker_iff_toPointHom_eq_zero,
    show (projection W U h).ker = cyclic W U from ker_veluIsogeny _ _]
  let e := Point.equivBaseChangeSelf W.toAffine
  change e X ∈ AddSubgroup.zmultiples (e U) ↔ _
  simp only [AddSubgroup.mem_zmultiples_iff, ← map_zsmul, e.injective.eq_iff]

private theorem torsion_card (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) = p^2 :=
  W.natCard_torsionBy (n := (p : ℤ))
    (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- In residue characteristic p a smooth elliptic curve has at most p
points killed by p. Any homomorphism into these points therefore loses
some nonzero p-torsion. -/
theorem exists_formal {B : ShortCurve} {s : Fibre B p}
    (W : WeierstrassCurve K) [W.IsElliptic] (M : Good s)
    (ρ : W.toAffine.Point →+ M.down) :
    ∃ X, X ≠ 0 ∧ p • X = 0 ∧ ρ X = 0 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let S := AddSubgroup.torsionBy M.down (p : ℤ)
  let f : T → S := fun x => ⟨ρ x.val, AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])⟩
  have : Finite S := M.bar.finite_torsionBy (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  have hn : ¬ Function.Injective f := by
    intro hi
    have hlt := WeierstrassCurve.natCard_torsionBy_lt p M.bar hp.out
      (Int.natCast_ne_zero.mpr hp.out.ne_zero) (dvd_refl (p : ℤ))
    exact (not_lt_of_ge (Nat.card_le_card_of_injective f hi))
      (hlt.trans_eq (torsion_card W (p := p)).symm)
  obtain ⟨x,y,he,hxy⟩ := Function.not_injective_iff.mp hn
  refine ⟨x.val - y.val, sub_ne_zero.mpr (mt Subtype.ext hxy),
    AddSubgroup.torsionBy.nsmul_iff.mp (T.sub_mem x.property y.property), ?_⟩
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun z : S => z.val) he

namespace Directions

section Groups

variable {G : Type} [AddCommGroup G] {u : Fin (p+1) → G} (hu : Directions p u)
include hu

omit hp in
theorem killed (i : Fin (p+1)) : p • u i = 0 := by
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hu.1 i).dvd

theorem not_mem {i j : Fin (p+1)} (h : i ≠ j) : u i ∉ AddSubgroup.zmultiples (u j) := by
  rintro ⟨k,hk⟩
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have h0 := Int.emod_nonneg k hp'.ne'
  have hlt := Int.emod_lt_of_pos k hp'
  let r : Fin p := ⟨(k % p).toNat, by omega⟩
  apply hu.2 i j h r
  have hr : (r.val : ℤ) = k % p := Int.toNat_of_nonneg h0
  have hz : (p : ℤ) • u j = 0 := by rw [natCast_zsmul, hu.killed]
  rw [← hk, ← natCast_zsmul, hr, Int.emod_def, sub_smul, mul_comm,
    mul_smul, hz, smul_zero, sub_zero]

theorem generates {i : Fin (p+1)} {x : G} (hx : x ≠ 0)
    (hm : x ∈ AddSubgroup.zmultiples (u i)) :
    AddSubgroup.zmultiples x = AddSubgroup.zmultiples (u i) := by
  have hc : Nat.card (AddSubgroup.zmultiples (u i)) = p := by
    rw [Nat.card_zmultiples, hu.1]
  have : Finite (AddSubgroup.zmultiples (u i)) :=
    Nat.finite_of_card_ne_zero (hc.trans_ne hp.out.ne_zero)
  have ht : p • x = 0 := by
    obtain ⟨k,rfl⟩ := hm
    rw [smul_comm, hu.killed, smul_zero]
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hm)
  rw [hc, Nat.card_zmultiples, addOrderOf_eq_prime ht hx]

theorem disjoint {i j : Fin (p+1)} (h : i ≠ j) :
    Disjoint (AddSubgroup.zmultiples (u i)) (AddSubgroup.zmultiples (u j)) := by
  refine AddSubgroup.disjoint_def.mpr fun {x} hi hj => ?_
  by_contra hx
  apply hu.not_mem h
  rw [← hu.generates hx hj, hu.generates hx hi]
  exact AddSubgroup.mem_zmultiples _

end Groups

private theorem card_nonzero (G : Type) [Zero G] [Finite G] :
    Nat.card {x : G // x ≠ 0} = Nat.card G - 1 := by
  let := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, Ne, Fintype.card_subtype_compl]
  simp

variable {W : WeierstrassCurve K} [W.IsElliptic] {u : Fin (p+1) → W.toAffine.Point}
  (hu : Directions p u)
include hu

/-- The p+1 directions partition the nonzero p-torsion. -/
theorem unique {X : W.toAffine.Point} (hX : X ≠ 0) (ht : p • X = 0) :
    ∃! i, X ∈ AddSubgroup.zmultiples (u i) := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let L := fun i => AddSubgroup.zmultiples (u i)
  have hL (i : Fin (p+1)) : Nat.card (L i) = p := by
    simp only [L, Nat.card_zmultiples, hu.1]
  have hT : Nat.card T = p^2 := torsion_card W
  have : Finite T := Nat.finite_of_card_ne_zero (hT.trans_ne (pow_ne_zero 2 hp.out.ne_zero))
  have (i : Fin (p+1)) : Finite (L i) :=
    Nat.finite_of_card_ne_zero ((hL i).trans_ne hp.out.ne_zero)
  have sub (i : Fin (p+1)) : L i ≤ T :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.torsionBy.nsmul_iff.mpr (hu.killed i))
  let f : (Σ i, {x : L i // x ≠ 0}) → {x : T // x ≠ 0} :=
    fun ⟨i,x⟩ => ⟨⟨x.val.val, sub i x.val.property⟩, fun he => x.property
      (Subtype.ext (congrArg (fun z : T => z.val) he))⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hxy : x.val.val = y.val.val := congrArg (fun z : {x : T // x ≠ 0} => z.val.val) he
    have hij : i = j := by
      by_contra h
      apply x.property
      exact Subtype.ext (AddSubgroup.disjoint_def.mp (hu.disjoint h) x.val.property
        (hxy.symm ▸ y.val.property))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext hxy))
  have hb : Function.Bijective f := by
    apply hi.bijective_of_nat_card_le
    rw [card_nonzero, hT, Nat.card_sigma]
    simp only [card_nonzero, hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have h1 := hp.out.one_lt
    rw [Nat.mul_sub, Nat.mul_one, add_mul, one_mul, sq]
    omega
  obtain ⟨⟨i,x⟩,he⟩ := hb.2 ⟨⟨X,AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩,
    fun h => hX (congrArg (fun z : T => z.val) h)⟩
  have hx : x.val.val = X := congrArg (fun z : {x : T // x ≠ 0} => z.val.val) he
  have hm : X ∈ L i := hx ▸ x.val.property
  refine ⟨i,hm,fun j hj => ?_⟩
  by_contra h
  exact hX (AddSubgroup.disjoint_def.mp (hu.disjoint h) hj hm)

/-- Any two different directions together generate all p-torsion. -/
theorem spans {i j : Fin (p+1)} (h : i ≠ j) (X : W.toAffine.Point) (ht : p • X = 0) :
    ∃ x ∈ AddSubgroup.zmultiples (u i), ∃ y ∈ AddSubgroup.zmultiples (u j), x + y = X := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let L := fun i => AddSubgroup.zmultiples (u i)
  have sub (k : Fin (p+1)) : L k ≤ T :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.torsionBy.nsmul_iff.mpr (hu.killed k))
  let f : L i × L j → T := fun z =>
    ⟨z.1.val + z.2.val, T.add_mem (sub i z.1.property) (sub j z.2.property)⟩
  have hi : Function.Injective f := by
    intro x y he
    have heq : x.1.val + x.2.val = y.1.val + y.2.val :=
      congrArg (fun z : T => z.val) he
    have hd : x.1.val - y.1.val = y.2.val - x.2.val := by
      rw [sub_eq_sub_iff_add_eq_add, heq, add_comm y.1.val]
    have h1 : x.1.val = y.1.val := by
      apply sub_eq_zero.mp
      apply AddSubgroup.disjoint_def.mp (hu.disjoint h)
      · exact (L i).sub_mem x.1.property y.1.property
      · rw [hd]
        exact (L j).sub_mem y.2.property x.2.property
    rw [h1] at heq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel heq))
  have hc : Nat.card T = p^2 := torsion_card W
  have : Finite T := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero 2 hp.out.ne_zero))
  have hb : Function.Bijective f := by
    apply hi.bijective_of_nat_card_le
    simp only [hc, Nat.card_prod, L, Nat.card_zmultiples, hu.1, sq, le_refl]
  obtain ⟨z,hz⟩ := hb.2 ⟨X, AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩
  exact ⟨z.1.val,z.1.property,z.2.val,z.2.property,congrArg (fun x : T => x.val) hz⟩

variable {A : Type} [AddCommGroup A] (red : W.toAffine.Point →+ A)

/-- With a nonzero formal point, either every p-torsion point specializes
to zero or exactly one of the cyclic kernels does. -/
theorem formal_or_unique (h : ∃ X, X ≠ 0 ∧ p • X = 0 ∧ red X = 0) :
    (∀ X, p • X = 0 → red X = 0) ∨ ∃! i, red (u i) = 0 := by
  obtain ⟨x,hx,ht,hr⟩ := h
  obtain ⟨i,hm,_⟩ := hu.unique hx ht
  have hi : AddSubgroup.zmultiples (u i) ≤ red.ker := by
    rw [← hu.generates hx hm]
    exact AddSubgroup.zmultiples_le.mpr hr
  by_cases h' : ∀ X, p • X = 0 → red X = 0
  · exact Or.inl h'
  right
  refine ⟨i,hi (AddSubgroup.mem_zmultiples _),fun j hj => ?_⟩
  by_contra hji
  have hj' : AddSubgroup.zmultiples (u j) ≤ red.ker := AddSubgroup.zmultiples_le.mpr hj
  apply h'
  intro X hX
  obtain ⟨a,ha,b,hb,rfl⟩ := hu.spans hji X hX
  exact red.ker.add_mem (hj' ha) (hi hb)

theorem card_formal (h : ∃ X, X ≠ 0 ∧ p • X = 0 ∧ red X = 0) :
    (∀ i, red (u i) = 0) ∨ ∃ i, red (u i) = 0 ∧ ∀ j, j ≠ i → red (u j) ≠ 0 := by
  rcases hu.formal_or_unique red h with hall | ⟨i,hi,honly⟩
  · exact Or.inl fun i => hall _ (hu.killed i)
  · exact Or.inr ⟨i,hi,fun j hji => mt (honly j) hji⟩

end Directions

#print axioms projection_kills_iff
#print axioms exists_formal
#print axioms Directions.killed
#print axioms Directions.not_mem
#print axioms Directions.generates
#print axioms Directions.disjoint
#print axioms Directions.unique
#print axioms Directions.spans
#print axioms Directions.formal_or_unique
#print axioms Directions.card_formal

end PrimeTwists.Hecke
