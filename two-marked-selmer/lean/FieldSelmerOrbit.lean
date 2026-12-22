import Mathlib

/-!
# A shadow of Shapiro's lemma for a cubic orbit

For the Klein four group V, project onto the line ⟨x⟩ by the additive
map which sends elements off the line to x and the line to zero. Summing
the projections over x gives the identity. Thus when the three nonzero
points form one orbit, pairing a cocycle with a single point over its
stabilizer detects its cohomology class.
-/

noncomputable section
open scoped Classical
namespace TwoMarked.FieldSelmer
namespace Four

variable {V G : Type*} [AddCommGroup V] [IsAddKleinFour V] [Group G] [DistribMulAction G V]

def project (x z : V) : V := if z = 0 ∨ z = x then 0 else x

omit [IsAddKleinFour V] in
theorem project_smul (g : G) (x z : V) :
    project (g • x) (g • z) = g • project x z := by
  simp only [project, smul_eq_zero_iff_eq, (MulAction.injective g).eq_iff]
  split <;> simp

theorem project_add (x y z : V) :
    project x (y + z) = project x y + project x z := by
  by_cases hy : y = 0
  · simp [hy,project]
  by_cases hz : z = 0
  · simp [hz,project]
  by_cases he : y = z
  · rw [he, IsAddKleinFour.add_self, IsAddKleinFour.add_self]; simp [project]
  have ha : y + z ≠ 0 := by simpa [add_eq_zero_iff_eq_neg, IsAddKleinFour.neg_eq_self]
  have hb : y + z ≠ y := by simpa
  have hc : y + z ≠ z := by simpa
  by_cases hx : x = 0
  · simp [hx,project]
  by_cases hxy : x = y
  · simp [hxy,project,ha,hb,hz,Ne.symm he]
  by_cases hxz : x = z
  · simp [hxz,project,ha,hc,hy,he]
  have h := IsAddKleinFour.eq_add_of_ne_all hy hz he hx hxy hxz
  simp only [project, hy, hz, Ne.symm hxy, Ne.symm hxz, h.symm, or_true,
    ite_true, or_self, ite_false, IsAddKleinFour.add_self]

theorem sum_project [Fintype V] (z : V) : ∑ x, project x z = z := by
  by_cases hz : z = 0
  · simp [project,hz]
  obtain ⟨y,hy,hyz⟩ : ∃ y : V, y ≠ 0 ∧ y ≠ z := by
    by_contra! ht
    have hc : Finset.univ ⊆ ({0,z} : Finset V) := by
      intro y _
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hn =>
        Finset.mem_singleton.mpr (ht y hn))
    have hle := Finset.card_le_card hc
    rw [Finset.card_univ,IsAddKleinFour.card_four',Finset.card_insert_of_notMem
      (by simpa using Ne.symm hz),Finset.card_singleton] at hle
    omega
  have ha : y + z ≠ 0 := by simpa [add_eq_zero_iff_eq_neg, IsAddKleinFour.neg_eq_self]
  have hb : y + z ≠ y := by simpa
  have hc : y + z ≠ z := by simpa
  rw [← IsAddKleinFour.eq_finset_univ hy hz hyz, Finset.sum_insert (by simp [ha,hb,hc]),
    Finset.sum_insert (by simp [hy,hyz]), Finset.sum_insert (by simp [hz]), Finset.sum_singleton]
  simp [project,hz,hc.symm,hyz.symm,add_right_comm y z y,IsAddKleinFour.add_self]

end Four

/-- A cocycle on V is a coboundary if it vanishes modulo ⟨T⟩ on
the stabilizer of a nonzero T and the other nonzero points are conjugate. -/
theorem detects {V G : Type*} [AddCommGroup V] [IsAddKleinFour V] [Group G]
    [DistribMulAction G V] (T : V) (h : ∀ x : V, x ≠ 0 → ∃ g : G, g • T = x)
    (c : G → V) (hc : ∀ g k, c (g * k) = c g + g • c k)
    (hv : ∀ g : G, g • T = T → c g = 0 ∨ c g = T) :
    ∃ P, ∀ g : G, g • P - P = c g := by
  have h' (x : V) : ∃ g : G, x ≠ 0 → g • T = x := by
    by_cases hx : x = 0
    · exact ⟨1,fun h => (h hx).elim⟩
    · exact (h x hx).imp fun _ he _ => he
  choose r hr using h'
  let d (x : V) := Four.project x (c (r x))
  have hd (g : G) (x : V) : d (g • x) = Four.project (g • x) (c g) + g • d x := by
    by_cases hx : x = 0
    · simp [hx,d,Four.project]
    let k := (r (g • x))⁻¹ * (g * r x)
    have hk : k • T = T := by
      unfold k
      rw [mul_smul,mul_smul,hr _ hx, inv_smul_eq_iff]
      exact (hr _ (mt (smul_eq_zero_iff_eq g).mp hx)).symm
    have p : Four.project T (c k) = 0 := ite_eq_left (hv k hk)
    have he : Four.project (g • x) (c (g * r x)) = d (g • x) := by
      have hr' := hr (g • x) (mt (smul_eq_zero_iff_eq g).mp hx)
      have hmul : g * r x = r (g • x) * k := (mul_inv_cancel_left _ _).symm
      rw [hmul,hc,Four.project_add]
      have hs := Four.project_smul (r (g • x)) T (c k)
      rw [hr',p,smul_zero] at hs
      rw [hs,add_zero]
    rw [← he,hc,Four.project_add, Four.project_smul]
  let : Finite V := Nat.finite_of_card_ne_zero (by simp)
  let _ := Fintype.ofFinite V
  refine ⟨∑ x, d x,fun g => ?_⟩
  have e : (∑ x, d x) = c g + g • ∑ x, d x := by
    calc
      _ = ∑ x, d (g • x) := (Equiv.sum_comp (MulAction.toPerm g) d).symm
      _ = _ := by
        simp only [hd,Finset.sum_add_distrib, ← Finset.smul_sum]
        congr 1
        exact (Equiv.sum_comp (MulAction.toPerm g) (fun z => Four.project z (c g))).trans
          (Four.sum_project _)
  rw [sub_eq_add_neg,IsAddKleinFour.neg_eq_self,add_comm]
  exact add_eq_of_eq_sub (by rw [sub_eq_add_neg,IsAddKleinFour.neg_eq_self]; exact e)

end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.detects
