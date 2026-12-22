import TransferencePencilFibre

/-! # Integer pair count for the repeated-root pencil

Partition by the exact sup height h of a primitive repeated root.
There are O(h) choices of that root. For each, the rank-one matrix
has O((hr)² r^ε) possibilities and the residual fibre costs O((r/h)³).
The product is uniform in h. -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

def edge (h : ℕ) (z : Bool × Bool × ℤ) : Coeff :=
  let t : ℤ := if z.2.1 then h else -(h:ℤ)
  if z.1 then (t,z.2.2) else (z.2.2,t)

def shell (h : ℕ) :=
  ((univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ segment h).image (edge h)

theorem mem_shell (c : Coeff) : c ∈ shell (height c) := by
  obtain ⟨a,b⟩ := c
  let h := height (a,b)
  have ha : a ∈ segment h := by
    rw [mem_segment]
    exact_mod_cast (show |a| ≤ (h:ℤ) by rw [abs_le]; simp only [h,height]; omega)
  have hb : b ∈ segment h := by
    rw [mem_segment]
    exact_mod_cast (show |b| ≤ (h:ℤ) by rw [abs_le]; simp only [h,height]; omega)
  have ht : h = max a.natAbs b.natAbs := rfl
  change (a,b) ∈ shell h
  by_cases H : a.natAbs = h
  · refine mem_image.mpr ⟨(true,decide (0 ≤ a),b),?_,?_⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,hb⟩⟩
    simp [edge]
    split <;> omega
  · refine mem_image.mpr ⟨(false,decide (0 ≤ b),a),?_,?_⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,ha⟩⟩
    simp [edge]
    split <;> omega

theorem shell_bound {h : ℕ} (hh : 1 ≤ h) : ((shell h).card:ℝ) ≤ 12*h := by
  have hb := segment_size (show (1:ℝ) ≤ h by exact_mod_cast hh)
  unfold shell
  apply (Nat.cast_le (α:=ℝ) |>.mpr card_image_le).trans
  simp only [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ S : Finset Pair,
      (∀ x ∈ S, Bounded r x.1 ∧ Bounded r x.2 ∧ Repeated x.1 x.2) →
        (S.card : ℝ) ≤ C * r^(6+ε) := by
  obtain ⟨K,hK,hk⟩ := rank_one hε
  refine ⟨20736*K,by positivity,?_⟩
  intro r hr S hs
  let heights := Icc 1 ⌊2*r⌋₊
  let ht (h : ℕ) (x : Pair) := ∃ c : Coeff, height c = h ∧ Root c x
  have hcover (x) (hx : x ∈ S) : ∃ h ∈ heights, ht h x := by
    obtain ⟨hu,hv,hp⟩ := hs _ hx
    obtain ⟨c,h₁,h₂,h₃⟩ := exists_root hu hv hp
    exact ⟨height c,mem_Icc.mpr ⟨h₁,Nat.le_floor h₂⟩,c,rfl,h₃⟩
  have hF (h) (hh : h ∈ heights) (F : Finset Pair) (hf : F ⊆ S) (he : ∀ x ∈ F, ht h x) :
      (F.card:ℝ) ≤ 10368*K*r^ε*r^5 := by
    obtain ⟨hl,hh'⟩ := mem_Icc.mp hh
    have hl' : (1:ℝ) ≤ h := by exact_mod_cast hl
    have hh'' : (h:ℝ) ≤ 2*r := (Nat.cast_le.mpr hh').trans (Nat.floor_le (by positivity))
    have hT (x) (hx : x ∈ F) : ∃ c ∈ shell h, height c = h ∧ Root c x := by
      obtain ⟨c,hc,h₁⟩ := he x hx
      exact ⟨c,hc ▸ mem_shell c,hc,h₁⟩
    have hG (c : Coeff) (_ : c ∈ shell h) (G : Finset Pair) (hg : G ⊆ F)
        (hgc : ∀ x ∈ G, height c = h ∧ Root c x) :
        (G.card:ℝ) ≤ (K * r^ε * (2*h*r)^2) * (3*(2*r / h))^3 := by
      rcases G.eq_empty_or_nonempty with h₁|⟨z,hz⟩
      · rw [h₁,card_empty,Nat.cast_zero]
        positivity
      obtain rfl := (hgc _ hz).1
      have hb (x) (hx : x ∈ G) : Bounded r x.1 ∧ Bounded r x.2 :=
        ⟨(hs _ (hf (hg hx))).1,(hs _ (hf (hg hx))).2.1⟩
      have hD : 1 ≤ 2*height c*r := by nlinarith
      have hD' : 2*height c*r ≤ 4*r^2 := by nlinarith
      have hc := hk r _ hr hD hD' (G.image (comb c)) (by
        intro B hB
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
        exact ⟨comb_bound (hb _ hx).1 (hb _ hx).2,(hgc _ hx).2.2.2.1⟩)
      apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
      apply cover G _ (fun R x => comb c x = R)
        (fun x hx => ⟨_,mem_image_of_mem (comb c) hx,rfl⟩)
      exact fun R _ J hj hJ => fibre J hl hh'' (fun x hx => hb x (hj hx))
        (fun x hx => (hgc _ (hj hx)).2) hJ
    have ht' := cover F (shell h) (fun c x => height c = h ∧ Root c x) hT hG
    apply (ht'.trans (mul_le_mul_of_nonneg_right (shell_bound hl) (by positivity))).trans_eq
    have hp : (0:ℝ) < h := zero_lt_one.trans_le hl'
    field_simp
    ring
  have hN : (heights.card:ℝ) ≤ 2*r := by
    rw [show heights.card = ⌊2*r⌋₊ by simp [heights,Nat.card_Icc]]
    exact Nat.floor_le (by positivity)
  apply ((cover S _ ht hcover hF).trans (mul_le_mul_of_nonneg_right hN (by positivity))).trans_eq
  rw [Real.rpow_add (by positivity), show r^(6:ℝ) = r^6 by norm_num]
  ring

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.count
