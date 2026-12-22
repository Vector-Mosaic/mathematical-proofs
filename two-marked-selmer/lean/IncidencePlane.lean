import IncidenceOpposite

/-!
# Reduction of the four-flag support to a split tensor in actual coordinates
-/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y z w : Flag p}

/-- Interpolation in a square using a horizontal pair and two points in
the rest of the square with distinct vertical coordinates. -/
theorem square {α : Type*} (F : α → α → Prop)
    (col : ∀ b a c, a ≠ c → F a b → F c b → ∀ d, F d b)
    (row : ∀ a b c, b ≠ c → F a b → F a c → ∀ d, F a d)
    {a b c d e f g : α} (hx : F a b) (hy : F c d) (hz : F c e) (hw : F f g)
    (hde : d ≠ e) (hac : a ≠ c) (hfc : f ≠ c) (hbg : b ≠ g) :
    ∀ i j, F i j := by
  have h := row c d e hde hy hz
  intro i
  exact row i b g hbg (col b a c hac hx (h b) i) (col g f c hfc hw (h g) i)

/-- The two-slot chart cannot contribute a plane witness. -/
theorem no_square (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (hw : B ∈ A w) (ha : Balanced x)
    {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l)
    (hy' : y j = x j ∧ y l = x l) (hz' : z j = x j ∧ z l = x l)
    (hw' : w j = x j ∧ w l = x l) (hi : y i = z i) (hk : y k ≠ z k)
    (hxy : x i ≠ y i) (hwy : w i ≠ y i) (hxw : x k ≠ w k) : False := by
  obtain ⟨t,ht⟩ := live ha l hb hr hn
  apply ht
  apply (value_zero _ _).mpr
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  let base := update t l (x l)
  let F := fun a b => zeroFlag B (update (update base k b) i a)
  have col : ∀ b a c, a ≠ c → F a b → F c b → ∀ d, F d b := by
    intro b a c
    exact chart_two B (update base k b) i a c
  have row : ∀ a b c, b ≠ c → F a b → F a c → ∀ d, F a d := by
    intro a b c
    have he : ∀ b, F a b ↔ zeroFlag B (update (update base i a) k b) := fun b => by
      unfold F
      rw [Function.update_comm (Ne.symm hik)]
    simp_rw [he]
    exact chart_two B (update base i a) k b c
  have sat (u : Flag p) (hu : B ∈ A u) (hu' : u j = x j ∧ u l = x l) : F (u i) (u k) := by
    have he : update (update base k (u k)) i (u i) = update u j (base j) := by
      funext a
      by_cases hai : a = i
      · subst a; simp [hij]
      have hm := mem_erase.mpr (show a ≠ i ∧ a ∈ univ from ⟨hai,mem_univ _⟩)
      rw [erase_three (show distinct i j k l from ⟨hij,hik,hil,hjk,hjl,hkl⟩)] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · simp [hai,hjk]
      · simp [hai,hjk.symm]
      · simp [hai,hkl.symm,hjl.symm,base,hu'.2]
    unfold F
    rw [he]
    exact (value_zero _ _).mp ((vanishes hu).2 _ _)
  have hh := square F col row (sat x hx ⟨rfl,rfl⟩) (sat y hy hy')
    (show F (y i) (z k) from hi.symm ▸ sat z hz hz') (sat w hw hw')
    hk hxy hwy hxw (base i) (base k)
  unfold F at hh
  rwa [update_eq_self,update_eq_self] at hh

omit [Fact p.Prime] in
theorem slots_eq (x y z : Flag p) (hs : slots x y = slots x z) (i : Fin 4) :
    x i = y i ↔ x i = z i := by
  have h : i ∈ slots x y ↔ i ∈ slots x z := by rw [hs]
  simpa [slots] using not_congr h

theorem plane_full (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (hw : B ∈ A w) (ha : Balanced x)
    {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (hs : slots x y = slots x z) (hs' : slots x y = slots x w)
    (hne : y ≠ z) {i : Fin 4} (hi : y i = z i) (hi' : y i ≠ w i) :
    ∀ m, x m ≠ y m := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hik : i ≠ k := by intro h; subst k; contradiction
  have hxy : x i ≠ y i := fun h => hi' (h.symm.trans ((slots_eq _ _ _ hs' i).mp h))
  have hxy' : x k ≠ y k := fun h => hk (h.symm.trans ((slots_eq _ _ _ hs k).mp h))
  have hxw := mt (slots_eq _ _ _ hs' k).mpr hxy'
  intro j hj
  obtain ⟨l,n,hd,hl⟩ := order hx hy ha hb hr hn hj hxy'
  have he : n = i := by
    have hij : i ≠ j := by intro h; subst j; contradiction
    have hil : i ≠ l := by intro h; subst l; contradiction
    have hm := mem_erase.mpr (show i ≠ j ∧ i ∈ univ from ⟨hij,mem_univ _⟩)
    rw [erase_three hd] at hm
    simp [hil,hik] at hm
    exact hm.symm
  subst n
  apply no_square hx hy hz hw ha hb hr hn (i := i) (j := j) (k := k) (l := l)
    (by unfold distinct at *; tauto)
    ⟨hj.symm,hl.symm⟩ _ _ hi hk hxy hi'.symm hxw
  · exact ⟨((slots_eq _ _ _ hs j).mp hj).symm,((slots_eq _ _ _ hs l).mp hl).symm⟩
  · exact ⟨((slots_eq _ _ _ hs' j).mp hj).symm,((slots_eq _ _ _ hs' l).mp hl).symm⟩

/-- Four selected singular flags with a repeated projection force a
rank-one split in a pair-only basis over the actual prime field. -/
theorem plane_reduction (X : Finset (Flag p)) (ha : ∀ x ∈ X, Balanced x)
    (h₂ : (2:ZMod p) ≠ 0) {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (hp : planeWitness (X.filter fun x => B ∈ A x)) :
    ∃ x ∈ X, ∃ y ∈ X, B ∈ A x ∧ B ∈ A y ∧ (∀ i, x i ≠ y i) ∧ Split B x y := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hs,hs',hne,i,hi,hi'⟩ := hp
  obtain ⟨h₁,hx⟩ := mem_filter.mp hx
  obtain ⟨h₂',hy⟩ := mem_filter.mp hy
  obtain ⟨_,hz⟩ := mem_filter.mp hz
  obtain ⟨_,hw⟩ := mem_filter.mp hw
  have h := plane_full hx hy hz hw (ha x h₁) hb hr hn hs hs' hne hi hi'
  refine ⟨x,h₁,y,h₂',hx,hy,h,?_⟩
  exact opposite_plane hx hy hz hw (ha y h₂') h₂ hb hr hn h
    (fun i => mt (slots_eq _ _ _ hs i).mpr (h i))
    (fun i => mt (slots_eq _ _ _ hs' i).mpr (h i)) hne hi hi'

end
end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.plane_reduction
