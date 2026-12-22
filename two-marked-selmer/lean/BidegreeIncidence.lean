import BidegreeNormal

/-!
# Counting integral Plücker arrays

A primitive normal of sup norm e gives a chart in which the first
three entries belong to the cyclic lattice of BidegreePlanes.
For the global bound we count all possible small normals.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

def Primitive (n : Normal) : Prop := ∃ a : Normal, ∑ i, n i * a i = 1

def front (n : Normal) : Triple := ![n 0,n 1,n 2]

def tripleOf (w : Array4) : Triple := ![w 1 2,w 2 0,w 0 1]

def SizeAtMost (w : Array4) (B : ℕ) : Prop := ∀ i j, |w i j| ≤ (B:ℤ)

variable {e B : ℕ} [NeZero e] {n : Normal} {w v : Array4}

omit [NeZero e] in
lemma front_primitive (hn : Primitive n) (he : n 3 = (e:ℤ)) :
    ∃ a : Fin 3 → ZMod e, ∑ i, a i * (front n i : ZMod e) = 1 := by
  obtain ⟨a,ha⟩ := hn
  rw [Fin.sum_univ_four,he] at ha
  have h : (((n 0*a 0+n 1*a 1+n 2*a 2+(e:ℤ)*a 3):ℤ):ZMod e) = 1 := by
    rw [ha]; simp
  refine ⟨fun i => (front a i : ZMod e), ?_⟩
  simpa [front, Fin.sum_univ_three, mul_comm] using h

omit [NeZero e] in
lemma triple_congruence (hw : Skew w) (ho : Orth w n) (he : n 3 = (e:ℤ)) :
    ∀ i j, (e:ℤ) ∣ front n i * tripleOf w j - front n j * tripleOf w i := by
  have h₀ := ho 0
  have h₁ := ho 1
  have h₂ := ho 2
  simp [Fin.sum_univ_four, diag_zero hw, hw 1 0, hw 2 1, hw 0 2,he] at h₀ h₁ h₂
  have h01 : (e:ℤ) ∣ n 0*w 2 0-n 1*w 1 2 := ⟨-w 2 3,by linarith⟩
  have h12 : (e:ℤ) ∣ n 1*w 0 1-n 2*w 2 0 := ⟨-w 0 3,by linarith⟩
  have h20 : (e:ℤ) ∣ n 2*w 1 2-n 0*w 0 1 := ⟨-w 1 3,by linarith⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [front, tripleOf] <;>
    first | assumption | rwa [←neg_sub,dvd_neg]

lemma triple_mem (hw : Skew w) (ho : Orth w n) (hs : SizeAtMost w B)
    (hn : Primitive n) (he : n 3 = (e:ℤ)) :
    tripleOf w ∈ planeCoords e B (front n) := by
  obtain ⟨a,ha⟩ := front_primitive hn he
  apply incidence_mem _ a ha (triple_congruence hw ho he)
  intro i
  fin_cases i
  · exact hs 1 2
  · exact hs 2 0
  · exact hs 0 1

lemma triple_inj (hw : Skew w) (hv : Skew v) (ho : Orth w n) (ho' : Orth v n)
    (he : n 3 = (e:ℤ)) (h : tripleOf w = tripleOf v) : w = v := by
  have hn : n 3 ≠ 0 := by rw [he]; exact_mod_cast NeZero.ne e
  have h12 : w 1 2 = v 1 2 := congrFun h 0
  have h20 : w 2 0 = v 2 0 := congrFun h 1
  have h01 : w 0 1 = v 0 1 := congrFun h 2
  have h₃ (i : Fin 4) (hi : i ≠ 3) : w i 3 = v i 3 := by
    have h₀ := ho i
    have h₁ := ho' i
    apply mul_right_cancel₀ hn
    fin_cases i <;>
      simp [Fin.sum_univ_four, diag_zero hw, diag_zero hv, hw 1 0, hw 2 1, hw 0 2,
        hv 1 0, hv 2 1, hv 0 2,h12,h20,h01] at h₀ h₁ hi <;> exact add_left_cancel (h₀.trans h₁.symm)
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag_zero hw, diag_zero hv, hw 1 0, hw 2 1, hw 0 2, hw 3 0, hw 3 1, hw 3 2,
      hv 1 0, hv 2 1, hv 0 2, hv 3 0, hv 3 1, hv 3 2,h12,h20,h01,h₃]

theorem fixed_normal (hB : 0 < B) (hn : Primitive n) (he : n 3 = (e:ℤ))
    (S : Finset Array4) (hS : ∀ w ∈ S, Skew w ∧ Orth w n ∧ SizeAtMost w B) :
    S.card * e^2 ≤ 9*B*e^2 + 216*B^3 := by
  have h : S.card ≤ (planeCoords e B (front n)).card := by
    apply card_le_card_of_injOn tripleOf
    · intro w hw
      obtain ⟨h₁,h₂,h₃⟩ := hS w hw
      exact triple_mem h₁ h₂ h₃ hn he
    · intro w hw v hv
      exact triple_inj (hS w hw).1 (hS v hv).1 (hS w hw).2.1 (hS v hv).2.1 he
  exact (Nat.mul_le_mul_right _ h).trans (plane_bound hB _)


abbrev Perm4 := Equiv.Perm (Fin 4)

def permute (σ : Perm4) (w : Array4) : Array4 := fun i j => w (σ i) (σ j)

lemma permute_inj (σ : Perm4) : Function.Injective (permute σ) := by
  intro w v h
  funext i j
  simpa [permute] using congrFun (congrFun h (σ.symm i)) (σ.symm j)

lemma permute_orth (σ : Perm4) (ho : Orth w n) : Orth (permute σ w) (n ∘ σ) := by
  intro i
  exact (Equiv.sum_comp σ (fun j => w (σ i) j * n j)).trans (ho (σ i))

lemma neg_orth (ho : Orth w n) : Orth w (-n) := by
  intro i
  simpa [mul_neg, sum_neg_distrib] using congrArg Neg.neg (ho i)

lemma ordered_pivot {i j : Fin 4} (hne : i ≠ j) : ∃ σ : Perm4, σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have hh : 0 ≠ τ.symm j := by
    rw [Ne, τ.eq_symm_apply]
    simpa [τ] using hne
  refine ⟨(Equiv.swap 1 (τ.symm j)).trans τ, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (show (0:Fin 4) ≠ 1 by decide) hh]; simp [τ]
  · simp

lemma max_pivot (hw : Skew w) (hs : SizeAtMost w B) (hne : ∃ i j, w i j ≠ 0) :
    ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ SizeAtMost w b ∧ ∃ σ : Perm4, permute σ w 0 1 = (b:ℤ) := by
  obtain ⟨⟨i,j⟩,_,hm⟩ := exists_max_image univ
    (fun t : Fin 4 × Fin 4 => |w t.1 t.2|) univ_nonempty
  have hmax (r s : Fin 4) : |w r s| ≤ |w i j| := hm (r,s) (mem_univ _)
  obtain ⟨r,s,h₀⟩ := hne
  have hpos : 0 < |w i j| := (abs_pos.mpr h₀).trans_le (hmax r s)
  have hij : i ≠ j := by
    rintro rfl
    simp [diag_zero hw] at hpos
  have hcast := Int.natCast_natAbs (w i j)
  refine ⟨(w i j).natAbs,by omega, by have := hs i j; omega, ?_, ?_⟩
  · intro r s
    rw [Int.natCast_natAbs]
    exact hmax r s
  · rcases le_total 0 (w i j) with h | h
    · obtain ⟨σ,hσ,hτ⟩ := ordered_pivot hij
      exact ⟨σ,by rw [permute,hσ,hτ,Int.natAbs_of_nonneg h]⟩
    · obtain ⟨σ,hσ,hτ⟩ := ordered_pivot hij.symm
      exact ⟨σ,by rw [permute,hσ,hτ,Int.natCast_natAbs,abs_of_nonpos h,hw j i]⟩

theorem small_primitive_normal (hw : Skew w) (hp : Plucker w)
    (hs : SizeAtMost w B) (hne : ∃ i j, w i j ≠ 0) :
    ∃ n : Normal, Primitive n ∧ (∀ i, |n i| ≤ 2 * (B.sqrt:ℤ)) ∧ Orth w n := by
  obtain ⟨b,hb,hle,hs',σ,hσ⟩ := max_pivot hw hs hne
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨m,⟨i,hi⟩,hm,ho⟩ := chart_normal (w:=permute σ w)
    (fun r s => hw (σ r) (σ s)) (fun r s u v => hp (σ r) (σ s) (σ u) (σ v))
    hσ (fun r s => hs' (σ r) (σ s))
  obtain ⟨d,n,hd,hdiv,hg⟩ := primitive_part m hi
  obtain ⟨a,ha⟩ := gcd_eq_sum_mul univ n
  rw [hg] at ha
  refine ⟨n ∘ σ.symm,⟨a ∘ σ.symm,(Equiv.sum_comp σ.symm
    (fun j => n j * a j)).trans ha.symm⟩,?_,?_⟩
  · intro j
    change |n (σ.symm j)| ≤ _
    calc
      _ ≤ |d| * |n (σ.symm j)| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hd)
      _ = |m (σ.symm j)| := by rw [hdiv,abs_mul]
      _ ≤ 2 * (b.sqrt:ℤ) := hm _
      _ ≤ _ := by gcongr
  · have hh : Orth (permute σ w) n := by
      intro j
      apply mul_left_cancel₀ hd
      rw [mul_zero, mul_sum, ←ho j]
      exact sum_congr rfl fun r _ => by rw [hdiv]; ring
    have he : permute σ.symm (permute σ w) = w := by funext i j; simp [permute]
    rw [← he]
    exact permute_orth σ.symm hh

end TwoMarked.Bidegree
