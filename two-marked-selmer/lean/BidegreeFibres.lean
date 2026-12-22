import BidegreeAbel

/-!
# Plane fibres and their weighted total
-/

namespace TwoMarked.Bidegree

open Finset Matrix
open scoped Classical

def height (w : Array4) : ℕ :=
  univ.sup fun i : Pair => (w i.1 i.2).natAbs

variable {w : Array4} {B p R : ℕ} {n : Normal} {A : Mat}

lemma height_le : height w ≤ B ↔ SizeAtMost w B := by
  unfold height SizeAtMost
  rw [Finset.sup_le_iff]
  constructor
  · intro h i j
    rw [←Int.natCast_natAbs]
    exact_mod_cast h (i,j) (mem_univ _)
  · rintro h ⟨i,j⟩ _
    have hi := h i j
    rw [←Int.natCast_natAbs] at hi
    exact_mod_cast hi

lemma height_chart (hw : Skew w) (hne : ∃ i j, w i j ≠ 0) :
    ∃ a b, w a b ≠ 0 ∧ (w a b).natAbs = height w := by
  obtain ⟨d,hd,h₁,h₂,σ,he⟩ := max_pivot hw (height_le.mp le_rfl) hne
  have hh := height_le.mpr h₂
  refine ⟨σ 0,σ 1,?_,?_⟩
  · unfold permute at he
    omega
  · unfold permute at he
    rw [he, Int.natAbs_natCast]
    omega

lemma plane_orthogonal {k : ℤ} (hk : k ≠ 0)
    (hne : ∃ i j, w i j ≠ 0)
    (he : ∀ i j : Pair, minors A i j = k * w i.1 i.2 * w j.1 j.2)
    (hn : Kills n A) : Orth w n := by
  obtain ⟨a,b,hab⟩ := hne
  intro i
  apply mul_left_cancel₀ (mul_ne_zero hk hab)
  rw [mul_zero,mul_sum]
  calc
    _ = ∑ j, n j * minors A (i,j) (a,b) := by
      apply sum_congr rfl
      intro j _
      rw [he]
      ring
    _ = A i a * (∑ j, n j * A j b) - A i b * (∑ j, n j * A j a) := by
      rw [mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      simp only [minors,of_apply]
      ring
    _ = _ := by rw [hn,hn,mul_zero,mul_zero,sub_zero]

variable {α : Type} {X Y : α → ℤ}

def StdFlag (p : ℕ) (X Y : α → ℤ) (P : Finset α) : Prop :=
  Set.InjOn (fun i => ((X i : ZMod p),(Y i : ZMod p))) ↑P ∧
  (∀ i ∈ P, Balanced p (X i) ∧ Balanced p (Y i))

def Valid (p R : ℕ) (X Y : α → ℤ) (t : α × Form) : Prop :=
  Balanced p (X t.1) ∧ Balanced p (Y t.1) ∧
  t.2 ∈ shortDual p (X t.1) (Y t.1) R ∧ t.2 ≠ 0

def FlagInj (p : ℕ) (X Y : α → ℤ) (S : Finset (α × Form)) : Prop :=
  Set.InjOn (fun i => ((X i : ZMod p),(Y i : ZMod p))) ↑(S.image Prod.fst)

lemma flag_subset {S T : Finset (α × Form)} (hs : FlagInj p X Y S) (ht : T ⊆ S) :
    FlagInj p X Y T :=
  Set.InjOn.mono (show (↑(T.image Prod.fst) : Set α) ⊆ ↑(S.image Prod.fst)
    from Finset.image_mono Prod.fst ht) hs

lemma plane_fibre_count (hp : p.Prime) (hR : R ≤ dualRadius p)
    (hw : planeSize w (height w)) (hg : primPlane w)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Supported w (mat t.2)) :
    S.card * (p*height w)^2 ≤ 400*R^2 := by
  obtain ⟨a,b,hpiv,hB⟩ := height_chart hw.1 hw.2.2.2
  have hpos : 0 < (p*height w)^2 := pow_pos
    (Nat.mul_pos hp.pos (by rw [←hB]; exact Int.natAbs_pos.mpr hpiv)) _
  let N := 100*R^2 / (p*height w)^2
  have hc : S.card ≤ N * (S.image Prod.fst).card := by
    apply card_le_mul_card_image
    intro j hj
    obtain ⟨t,ht,htj⟩ := mem_image.mp hj
    have hx : Balanced p (X j) := htj ▸ (hS t ht).1.1
    have hy : Balanced p (Y j) := htj ▸ (hS t ht).1.2.1
    let V := S.filter fun v => v.1 = j
    have hinj : Set.InjOn Prod.snd (↑V : Set (α × Form)) := by
      intro r hr s hs he
      exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm) he
    rw [← card_image_of_injOn hinj]
    apply (Nat.le_div_iff_mul_le hpos).mpr
    apply plane_chart_count hp hx hy hR hw hg hpiv hB
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨hs,rfl⟩ := mem_filter.mp hr
    exact ⟨(hS r hs).1.2.2.1,(hS r hs).1.2.2.2,(hS r hs).2⟩
  by_cases ht : S.Nonempty
  · obtain ⟨r,hr⟩ := ht
    obtain ⟨⟨hx,hy,hz,hne⟩,hs⟩ := hS r hr
    have hlim := pivot_limit hp hx hy hR hz hne hw.1 hg hs hpiv
    rw [hB] at hlim
    have hflag : (S.image Prod.fst).card ≤ 4 := by
      apply plane_flags hp (pivot_small hp hR hlim) hw _ X Y hi
      intro j hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      obtain ⟨⟨hx',hy',hz',hne'⟩,hs'⟩ := hS t ht
      exact ⟨hx',hy',plane_incident hp (by have := radius_small hp.pos; omega) hz' hne' hs'⟩
    calc
      _ ≤ N * 4 * (p*height w)^2 := Nat.mul_le_mul_right _
        (hc.trans (Nat.mul_le_mul_left _ hflag))
      _ = (N * (p*height w)^2) * 4 := by ring
      _ ≤ (100*R^2)*4 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp ht]


lemma low_has_plane (hp : p.Prime) (hR : R ≤ dualRadius p)
    {t : α × Form} (ht : Valid p R X Y t)
    (hl : Low (mat t.2)) (hn : Kills n (mat t.2)) :
    ∃ w, planeSize w (height w) ∧ primPlane w ∧ Orth w n ∧
      Supported w (mat t.2) ∧ height w ≤ 2*R/p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hx,hy,hz,hne⟩ := ht
  obtain ⟨i,j,hij⟩ := mat_nonzero_minor hp hx hy
    (dual_mono hz (by omega)) hne
  obtain ⟨w,k,hk,_,hg,hw,hpl,hs,he⟩ := plane_decompose hz hl hij
  have hnw : ∃ a b, w a b ≠ 0 :=
    ⟨i.1,i.2,fun h => hij (by rw [he,h,mul_zero,zero_mul])⟩
  refine ⟨w,⟨hw,hpl,height_le.mp le_rfl,hnw⟩,hg,plane_orthogonal hk hnw he hn,hs,?_⟩
  obtain ⟨a,b,hpiv,hB⟩ := height_chart hw hnw
  rw [Nat.le_div_iff_mul_le hp.pos,mul_comm,←hB]
  exact pivot_limit hp hx hy hR hz hne hw hg hs hpiv

theorem rank_two_weighted (hp : p.Prime) (hR : R ≤ dualRadius p)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Low (mat t.2) ∧ Kills n (mat t.2))
    {J D C : ℕ} (hn : ∀ B, 0 < B → B ≤ 2*R/p → ∀ H : Finset Array4,
      (∀ w ∈ H, planeSize w B ∧ Orth w n) → J*H.card ≤ D*B + C*B^3) :
    S.card * (J * p^2) ≤ 400*R^2 * (4*D + 3*C*(2*R/p)) := by
  choose! W hw using fun t ht => low_has_plane hp hR (hS t ht).1
    (hS t ht).2.1 (hS t ht).2.2
  let H := S.image W
  let fiber (w : Array4) := S.filter fun t => W t = w
  let f (w : Array4) := (fiber w).card * (J*p^2)
  have he : ∑ w ∈ H, f w = S.card * (J*p^2) := by
    simp only [f,fiber,H,←sum_mul,sum_card_fiberwise_eq_card_filter]
    rw [filter_true_of_mem (fun t ht => mem_image_of_mem W ht)]
  rw [←he]
  apply abel_count (J:=J) H height f
  · intro w h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hh,_,_,_,hT⟩ := hw t ht
    obtain ⟨a,b,hpiv,hB⟩ := height_chart hh.1 hh.2.2.2
    exact ⟨by rw [←hB]; exact Int.natAbs_pos.mpr hpiv,hT⟩
  · intro w h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hh,hg,_,_,_⟩ := hw t ht
    have hs : fiber (W t) ⊆ S := filter_subset _ _
    have h₁ := plane_fibre_count hp hR hh hg (fiber (W t)) (flag_subset hi hs)
    have h₂ : (fiber (W t)).card * (p*height (W t))^2 ≤ 400*R^2 := by
      apply h₁
      intro r hr
      obtain ⟨hr',he'⟩ := mem_filter.mp hr
      exact ⟨(hS r hr').1,he' ▸ (hw r hr').2.2.2.1⟩
    calc
      _ = (fiber (W t)).card * (p*height (W t))^2 * J := by unfold f; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  · intro B hB
    by_cases hpos : 0 < B
    · apply hn B hpos hB
      intro w h
      obtain ⟨hs,hb⟩ := mem_filter.mp h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨⟨h₁,h₂,_,h₃⟩,_,ho,_,_⟩ := hw t ht
      exact ⟨⟨h₁,h₂,height_le.mp hb,h₃⟩,ho⟩
    · have h₀ : (H.filter fun w => height w ≤ B) = ∅ := by
        ext w
        simp only [mem_filter,notMem_empty,iff_false]
        rintro ⟨h,hb⟩
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        have hh := (hw t ht).1
        obtain ⟨a,b,hpiv,hb'⟩ := height_chart hh.1 hh.2.2.2
        have := Int.natAbs_pos.mpr hpiv
        omega
      rw [h₀]
      simp

lemma radius_sq (hp : p.Prime) (hR : R ≤ dualRadius p) : R^2 ≤ p^3 := by
  have hs : 1000 * dualRadius p ≤ p * (p.sqrt + 1) := Nat.mul_div_le _ _
  have ht : p.sqrt ≤ p := by nlinarith [Nat.sqrt_le p]
  have h₂ : (p.sqrt+1)^2 ≤ 4*p := by nlinarith [Nat.sqrt_le p,hp.pos]
  nlinarith [Nat.mul_le_mul_left (p^2) h₂,Nat.pow_le_pow_left hs 2,Nat.pow_le_pow_left hR 2]

theorem rank_two_global (hp : p.Prime) (hR : R ≤ dualRadius p)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Low (mat t.2)) :
    S.card ≤ 3135283200*p^2 := by
  let T := 2*R/p
  have h := rank_two_weighted (n:=0) (J:=1) (D:=0) (C:=653184*T) hp hR S hi
    (fun t ht => ⟨(hS t ht).1,(hS t ht).2,by intro j; simp⟩)
  have hb : S.card * (1*p^2) ≤ 400*R^2*(4*0 + 3*(653184*T)*T) := by
    apply h
    intro B hB hT H hh
    have h' : H.card ≤ 653184*B^4 := global_planes hB H (fun w hw => (hh w hw).1)
    rw [one_mul,zero_mul,zero_add]
    exact h'.trans (by rw [pow_succ' B 3,←mul_assoc]; gcongr)
  have hs := radius_sq hp hR
  have hT : T^2 ≤ 4*p := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
    rw [←mul_pow]
    exact (Nat.pow_le_pow_left (Nat.mul_div_le (2*R) p) 2).trans (by nlinarith)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 2)
  rw [one_mul] at hb
  calc
    _ ≤ _ := hb
    _ = 783820800 * R^2 * T^2 := by ring
    _ ≤ 783820800 * p^3 * (4*p) := by gcongr
    _ = _ := by ring

theorem rank_two_fixed {e : ℕ} [NeZero e] (hp : p.Prime) (hR : R ≤ dualRadius p)
    (h₃ : R^3 ≤ p^4*e^2) (hn : Primitive n) (σ : Perm4) (he : n (σ 3) = (e:ℤ))
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Low (mat t.2) ∧ Kills n (mat t.2)) :
    S.card ≤ 532800*p := by
  have h := rank_two_weighted (J:=e^2) (D:=9*e^2) (C:=216) hp hR S hi hS
  have hb : S.card * (e^2*p^2) ≤ 400*R^2*(4*(9*e^2)+3*216*(2*R/p)) := by
    apply h
    intro B hB _ H hh
    rw [mul_comm, mul_right_comm 9]
    have hnp : Primitive (n ∘ σ) := by
      obtain ⟨a,ha⟩ := hn
      exact ⟨a ∘ σ,(Equiv.sum_comp σ (fun i => n i * a i)).trans ha⟩
    rw [← card_image_of_injective H (permute_inj σ)]
    apply fixed_normal hB hnp he
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact ⟨fun i j => (hh w hw).1.1 (σ i) (σ j),permute_orth σ (hh w hw).2,
      fun i j => (hh w hw).1.2.2.1 (σ i) (σ j)⟩
  have hp' := hp.pos
  have hepos := NeZero.pos e
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < e^2*p^2)
  apply Nat.le_of_mul_le_mul_right _ hp'
  have hs := radius_sq hp hR
  calc
    _ ≤ _ := Nat.mul_le_mul_right p hb
    _ = 14400 * R^2 * e^2 * p + 259200 * R^2 * (p*(2*R/p)) := by ring
    _ ≤ 14400 * p^3 * e^2 * p + 259200 * R^2 * (2*R) :=
      Nat.add_le_add (by gcongr) (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
    _ = 14400 * p^3 * e^2 * p + 518400 * R^3 := by ring
    _ ≤ 14400 * p^3 * e^2 * p + 518400 * (p^4 * e^2) := by gcongr
    _ = _ := by ring

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.rank_two_global
#print axioms TwoMarked.Bidegree.rank_two_fixed
