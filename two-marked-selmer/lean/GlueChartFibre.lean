import GlueChart

/-! # Every tensor in a local chart has exactly e preimages

Recover the label from the invariant. With this label held fixed, the
whole preimage is precisely the fibre already counted on the group.
-/

noncomputable section
open MeasureTheory Filter Topology TwoMarked.Orbit TwoMarked.Jacobian TwoMarked.SectionAtlas
open scoped ENNReal TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Glue.Packet

variable {p : ℕ} [Fact p.Prime] {ι : Type}
  {U : Set (Z ℚ_[p])} {E : ι × ↥U ≃ ↥(K p)}
  {P : Patch ℚ_[p]} {A : Set (Y ℚ_[p])} {i : Fin P.n} {Q : Set (LocalCoset p)}
  {a : Y ℚ_[p]} {w : V ℚ_[p]}

def attach (a : Y ℚ_[p]) (t : ↥Q × ι × ↥U) : (↥Q × ι) × V ℚ_[p] :=
  ((t.1,t.2.1),Jacobian.join t.2.2.val a)

theorem attach_injective (a : Y ℚ_[p]) :
    Function.Injective (attach (Q := Q) (U := U) (ι := ι) a) := by
  rintro ⟨q,k,v⟩ ⟨r,j,u⟩ h
  have hi : (q,k) = (r,j) := congrArg Prod.fst h
  have hh : v.val = u.val := congrArg z (congrArg Prod.snd h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  rw [Subtype.ext hh]

variable {c : ι → G' ℚ_[p]}

theorem pack_eq (B : Mat ℚ_[p]) : pack B = w ↔ B = pack.symm w :=
  ⟨fun h => by rw [← h,LinearEquiv.symm_apply_apply],
   fun h => by rw [h,LinearEquiv.apply_symm_apply]⟩

theorem fibre_eq (hE : Represents c E) (hs : ∀ a ∈ A, P.At a)
    (ha : a ∈ A) {g : G ℚ_[p]} (hg : g • P.rep i a = pack.symm w) :
    Area.fibre (chartMap (Q := Q) c (P.σ i)) (fun _ => source U A) w =
      attach a '' fixedFibre E Q (P.rep i a) (pack.symm w) := by
  ext ⟨⟨q,k⟩,x⟩
  constructor
  · rintro ⟨⟨hz,hy⟩,(he : chartMap c (P.σ i) (q,k) x = w)⟩
    rw [chart_eq c hE i q k x hz,pack_eq] at he
    have hax := unique_label (hs _ hy) (hs _ ha) (he.trans hg.symm)
    subst a
    exact ⟨(q,k,⟨z x,hz⟩),he, by simp [attach]⟩
  · rintro ⟨⟨r,j,u⟩,hu,h⟩
    change ((r,j),Jacobian.join u.val a) = ((q,k),x) at h
    obtain ⟨h₁,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    change point E r (j,u) • P.rep i a = pack.symm w at hu
    refine ⟨⟨u.property,ha⟩,?_⟩
    change chartMap c (P.σ i) (r,j) (Jacobian.join u.val a) = w
    rw [chart_eq c hE i r j (Jacobian.join u.val a) u.property]
    change pack (point E r (j,u) • P.rep i a) = w
    rw [hu,LinearEquiv.apply_symm_apply]

theorem mem_range (hE : Represents c E) (hq : ∀ a ∈ A, choices (P.rep i a) = Q)
    (hw : (Area.fibre (chartMap (Q := Q) c (P.σ i)) (fun _ => source U A) w).Nonempty) :
    w ∈ saturation P i A := by
  obtain ⟨⟨⟨q,k⟩,x⟩,⟨hz,hy⟩,(he : chartMap c (P.σ i) (q,k) x = w)⟩ := hw
  rw [chart_eq c hE i q k x hz,pack_eq] at he
  exact ⟨he ▸ point_integral E (hq _ hy) _ _,_,hy,_,he⟩

theorem saturation_union (hE : Represents c E) (hs : ∀ a ∈ A, P.At a)
    (hq : ∀ a ∈ A, choices (P.rep i a) = Q) :
    saturation P i A = ⋃ k : ↥Q × ι, chartMap c (P.σ i) k '' (source U A) := by
  ext y
  rw [Set.mem_iUnion]
  have h : (∃ k : ↥Q × ι, y ∈ chartMap c (P.σ i) k '' source U A) ↔
      (Area.fibre (chartMap (Q := Q) c (P.σ i)) (fun _ => source U A) y).Nonempty :=
    ⟨fun ⟨k,x,hx,he⟩ => ⟨(k,x),hx,he⟩,fun ⟨⟨k,x⟩,hx,he⟩ => ⟨k,x,hx,he⟩⟩
  rw [h]
  refine ⟨?_,mem_range hE hq⟩
  rintro ⟨hy,a,ha,g,hg⟩
  rw [fibre_eq hE hs ha hg]
  exact ((fixed_nonempty E (hq a ha)).mpr ⟨hy,g,hg⟩).image _

theorem encard_fibre (hE : Represents c E) (hs : ∀ a ∈ A, P.At a)
    (hq : ∀ a ∈ A, choices (P.rep i a) = Q) (hp : 0 < P.e) (w : V ℚ_[p]) :
    ((Area.fibre (chartMap (Q := Q) c (P.σ i)) (fun _ => source U A) w).encard : ℝ≥0∞) =
      (saturation P i A).indicator (fun _ => (P.e : ℝ≥0∞)) w := by
  by_cases hw : w ∈ saturation P i A
  · rw [Set.indicator_of_mem hw]
    obtain ⟨hI,a,ha,g,hg⟩ := hw
    let hcard : Nat.card (Stab (P.rep i a)) = P.e := (hs _ ha).stab i
    have : Finite (Stab (P.rep i a)) := Nat.finite_of_card_ne_zero (hcard.trans_ne hp.ne')
    rw [fibre_eq hE hs ha hg, (attach_injective _).encard_image,← ENat.card_coe_set_eq,
      ENat.card_congr (fixed_equiv E (hq _ ha) hI hg), ENat.card_eq_coe_natCard, hcard]
    simp
  · rw [Set.indicator_of_notMem hw, Set.not_nonempty_iff_eq_empty.mp (mt (mem_range hE hq) hw)]
    simp

end TwoMarked.Glue.Packet

