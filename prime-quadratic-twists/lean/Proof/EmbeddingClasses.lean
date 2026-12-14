import CMType

/-!
# The classification on oriented embedding classes

Injectivity and surjectivity use conjugacy on the entire ring of
integers. The choice of the representative of each orbit disappears.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField
open CMWindow
variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p} {n : ℕ}
    {P : SpecialFibre n s} {F : Domain} {D : ℤ} {m : ℕ} {H : Fundamental D m}
    {ι : F.K →ₐ[ℚ] Tate.K} {X : Packet n F → Tate.Points B.model}

namespace Setting
variable (W : Setting P H F ι) (L : Classification P F (residue s F ι) X)

def toPacket (o : W.Source) : Packet n F :=
  packet L.lab o.val.1 (W.typed o)

theorem injective : Function.Injective (W.toPacket L) := by
  rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ h
  have hij : i = j := L.index _ _ _ _ h
  subst j
  have he := (fullEmbedding_related H F W.hc (W.M.A i) x.out y.out).mp
    ((L.conjugate i _ _).mp h)
  rw [Quotient.out_eq', Quotient.out_eq'] at he
  exact Subtype.ext (congrArg (Sigma.mk i) he)

theorem surjective : Function.Surjective (W.toPacket L) := by
  intro u
  obtain ⟨i,⟨f,hf⟩,rfl⟩ := L.onto u
  obtain ⟨x,rfl⟩ := (fullEmbedding H F W.hc (W.M.A i)).surjective f
  let o : W.M.Orbits m := ⟨i,Quotient.mk'' x⟩
  have he : (Quotient.mk'' o.2.out : (W.M.A i).ShellOrbit (D.natAbs*m)) = Quotient.mk'' x :=
    Quotient.out_eq' _
  have ht : (W.M.read H o).1 = root s F ι := by
    obtain ⟨g,hg⟩ := Quotient.exact' he
    change (H.read (W.M.localAction i) o.2.out).1 = _
    exact (congrArg Prod.fst ((congrArg (H.read (W.M.localAction i)) hg.symm).trans
      (H.read_smul (W.M.localAction i) g x))).trans (by
      exact (W.tangent i x).mpr hf)
  refine ⟨⟨o,ht⟩, ?_⟩
  exact (L.conjugate i _ _).mpr
    ((fullEmbedding_related H F W.hc (W.M.A i) o.2.out x).mpr he)

def param : W.Source ≃ Packet n F :=
  Equiv.ofBijective (W.toPacket L) ⟨W.injective L,W.surjective L⟩

#print axioms param
end Setting
end PrimeTwists.Canonical
