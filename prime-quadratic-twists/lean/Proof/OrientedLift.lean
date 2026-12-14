import PrimeTwists.LevelPairs

/-!
# Forgetting the tangent in a lifting correspondence

The two opposite embeddings have opposite tangent roots. Exactly one lies
at the chosen root. This picks a representative of the unordered pair
without changing the supersingular index or its reduction place.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical
open CMWindow

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {n : ℕ} {D : ℤ} {M : ReductionModel n D s} {m : ℕ}

/-- The oriented classes with the specified tangent root. -/
abbrev AtRoot (F : Fundamental D m) (M : ReductionModel n D s) (t : s.field) :=
  {o : M.Orbits m // (M.read F o).1 = t}

variable (F : Fundamental D m) (t : s.field)
    (ht : t ^ 2 = algebraMap (ZMod p) s.field ((1 - 4*c D m : ℤ) : ZMod p))
    (hn : t ≠ -t)

include ht in
private theorem root_cases (o : M.Orbits m) :
    (M.read F o).1 = t ∨ (M.read F o).1 = -t := by
  apply eq_or_eq_neg_of_sq_eq_sq
  change (M.localAction o.1).tangent ((M.A o.1).ι o.2.out.val) ^ 2 = t ^ 2
  rw [ht, ← map_pow, (M.A o.1).shell_square, map_neg, map_natCast,
    map_intCast, F.eq, Int.cast_neg, Int.cast_natCast]

private def orientAt (o : M.Orbits m) : AtRoot F M t :=
  ⟨if (M.read F o).1 = t then o else M.opposite o, by
    split
    · assumption
    · rename_i h
      rw [M.read_opposite, (root_cases F t ht o).resolve_left h, neg_neg]⟩

private theorem orientAt_pos (o : M.Orbits m) (ho : (M.read F o).1 = t) :
    orientAt F t ht o = (⟨o,ho⟩ : AtRoot F M t) := by
  apply Subtype.ext
  exact ite_eq_left ho

private theorem orientAt_index (o : M.Orbits m) : (orientAt F t ht o).val.1 = o.1 := by
  simp only [orientAt]
  split <;> rfl

include hn in
private theorem orientAt_opposite (o : M.Orbits m) :
    orientAt F t ht (M.opposite o) = orientAt F t ht o := by
  apply Subtype.ext
  simp only [orientAt, M.read_opposite, M.opposite_sq]
  rcases root_cases F t ht o with h | h <;> simp [h, Ne.symm hn]

include hn in
private theorem orientAt_eq (o o' : M.Orbits m) :
    orientAt F t ht o = orientAt F t ht o' ↔ o = o' ∨ o = M.opposite o' := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    simp only [orientAt] at he
    split at he <;> split at he
    · exact .inl he
    · exact .inr he
    · exact .inr (by rw [← he, M.opposite_sq])
    · exact .inl (by simpa only [M.opposite_sq] using congrArg M.opposite he)
  · rintro (rfl | rfl)
    · rfl
    · exact orientAt_opposite F t ht hn _

private def orbitOf (i : M.I) (f : EmbeddingAt M m i) : M.Orbits m :=
  ⟨i, Quotient.mk'' ((F.embedding (M.A i)).symm f)⟩

private theorem orbitOf_apply (i : M.I) (x : M.Vectors m i) :
    orbitOf (M:=M) F i (F.embedding (M.A i) x) = ⟨i,Quotient.mk'' x⟩ := by
  simp only [orbitOf, Equiv.symm_apply_apply]

private theorem orbitOf_out (o : M.Orbits m) :
    orbitOf (M:=M) F o.1 (F.embedding (M.A o.1) o.2.out) = o := by
  rw [orbitOf_apply, Quotient.out_eq']

private theorem read_mk (i : M.I) (x : M.Vectors m i) :
    M.read F ⟨i,Quotient.mk'' x⟩ = F.read (M.localAction i) x := by
  let a : (M.A i).ShellOrbit (D.natAbs*m) := Quotient.mk'' x
  have he : Quotient.mk'' a.out = (Quotient.mk'' x : (M.A i).ShellOrbit (D.natAbs*m)) :=
    Quotient.out_eq' a
  obtain ⟨g,hg⟩ := Quotient.exact' he
  change F.read (M.localAction i) a.out = _
  rw [← hg, F.read_smul]

variable {Pairs : Type} (e : AtRoot F M t ≃ Pairs) (l : Pairs → Level.Values n)
    (hl : ∀ o, l (e o) = (M.read F o.val).2)

/-- The oriented bijection yields the unordered lifting correspondence. -/
def forget : Unordered M m where
  Pairs := Pairs
  lift i f := e (orientAt F t ht (orbitOf (M:=M) F i f))
  onto y := by
    obtain ⟨o,rfl⟩ := e.surjective y
    refine ⟨o.val.1,F.embedding (M.A o.val.1) o.val.2.out,?_⟩
    rw [orbitOf_out, orientAt_pos F t ht o.val o.property]
  unique i j f g h := by
    have he := congrArg (fun v : AtRoot F M t => v.val.1) (e.injective h)
    rw [orientAt_index, orientAt_index] at he
    exact he
  fibre i f g := by
    obtain ⟨x,rfl⟩ := (F.embedding (M.A i)).surjective f
    obtain ⟨y,rfl⟩ := (F.embedding (M.A i)).surjective g
    have hneg : (F.embedding (M.A i) y).comp QuadraticAlgebra.starAlgEquiv.toAlgHom =
        F.embedding (M.A i) (-y) := ((M.A i).equiv_neg F.pos _ F.eq F.negative y).symm
    rw [e.injective.eq_iff, orientAt_eq F t ht hn, orbitOf_apply, orbitOf_apply,
      hneg, F.related_iff, F.related_iff, ← (M.A i).neg_mk]
    simp only [ReductionModel.opposite, Sigma.mk.injEq, heq_eq_eq, true_and]
  level := l
  t := t
  root := ht
  specialize i f hf j := by
    obtain ⟨x,rfl⟩ := (F.embedding (M.A i)).surjective f
    rw [Fundamental.embedding, OrderLattice.equiv_apply] at hf
    have ho : (M.read F ⟨i,Quotient.mk'' x⟩).1 = t := by rw [read_mk]; exact hf
    rw [orbitOf_apply, orientAt_pos F t ht _ ho, hl, read_mk]
    rfl

theorem forget_q (o : AtRoot F M t) : (forget F t ht hn e l hl).q F o.val = e o := by
  change e (orientAt F t ht (orbitOf (M:=M) F o.val.1 (F.embedding _ o.val.2.out))) = e o
  rw [orbitOf_out, orientAt_pos F t ht o.val o.property]

theorem forget_q_index (o : M.Orbits m) :
    ∃ v : AtRoot F M t, v.val.1 = o.1 ∧ (forget F t ht hn e l hl).q F o = e v := by
  refine ⟨orientAt F t ht o, orientAt_index F t ht o, ?_⟩
  change e (orientAt F t ht (orbitOf (M:=M) F o.1 (F.embedding _ o.2.out))) = _
  rw [orbitOf_out]

#print axioms forget
#print axioms forget_q
#print axioms forget_q_index
end PrimeTwists.Canonical
