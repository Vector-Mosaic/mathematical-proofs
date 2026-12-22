import JacobianPadicPatch

/-! # Counting active branches at a fixed p-adic label -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)

def allowed (j : ℕ) (x : Y ℤ_[p]) : Finset (Fin (d.D.patch j).n) :=
  Finset.univ.filter (fun i =>
    d.test (LocalLift.HasRoot ((d.D.patch j).rep i (includeLabel p x))))

def active (j : ℕ) (x : Y ℤ_[p]) : Finset ℕ :=
  (d.allowed j x).image (fun i => d.number.symm ⟨j,i⟩)

theorem active_card (j : ℕ) (x : Y ℤ_[p]) :
    (d.active j x).card = (d.allowed j x).card := by
  apply Finset.card_image_of_injective
  intro i k he
  exact eq_of_heq (Sigma.mk.inj (d.number.symm.injective he)).2

variable {j : ℕ} {x : Y ℤ_[p]}

theorem active_iff (hx : x ∈ d.L) (hj : includeLabel p x ∈ d.D.region j) (l : ℕ) :
    l ∈ d.active j x ↔ x ∈ d.atlas.labels l := by
  constructor
  · intro hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    change includeLabel p x ∈ d.region (d.number (d.number.symm ⟨j,i⟩))
    rw [Equiv.apply_symm_apply]
    exact ⟨hj,mem_image_of_mem _ hx,(Finset.mem_filter.mp hi).2⟩
  · obtain ⟨⟨k,i⟩,rfl⟩ := d.number.symm.surjective l
    change includeLabel p x ∈ d.region (d.number (d.number.symm ⟨k,i⟩)) → _
    rw [Equiv.apply_symm_apply]
    intro hl
    have e : k = j := by
      by_contra hn
      exact disjoint_left.mp (d.h.disj hn) hl.1 hj
    subst k
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.2.2⟩,rfl⟩

theorem active_order {l : ℕ} (hl : l ∈ d.active j x) :
    d.atlas.e l = (d.D.patch j).e := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  simp [atlas]

def Ratio (r : ℝ) : Prop :=
  ∀ a ∈ d.L, ∀ j, includeLabel p a ∈ d.D.region j →
    ((d.allowed j a).card : ℝ) * r = ((d.D.patch j).n : ℝ)

theorem doubling {r : ℝ} (hc : d.Ratio r) (hx : x ∈ d.L) (hg : Good (includeLabel p x)) :
    d.atlas.Doubling x (padicNorm p 2 : ℝ) r := by
  have hm : includeLabel p x ∈ ⋃ j, d.D.region j := by
    rw [d.h.union]
    exact ⟨hg,fun i => (x i).norm_le_one⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  refine ⟨d.active j x,(d.D.patch j).e,(d.D.patch j).n,1,d.active_iff hx hj,
    fun _ h => d.active_order h,d.h.epos _,by exact_mod_cast d.h.npos j,?_,?_⟩
  · rw [mul_one,d.active_card,hc x hx j hj]
  have hu : (padicNorm p 2 : ℝ) = if p = 2 then (2 : ℝ)⁻¹ else 1 := by
    simpa [Covolume.primeNorm] using Covolume.primeNorm_eq (Fact.out : p.Prime) Nat.prime_two
  rw [hu,d.h.order,Nat.cast_mul,mul_one]
  split <;> norm_num
  ring

end Sieve
end TwoMarked.Jacobian.FinitePlace
