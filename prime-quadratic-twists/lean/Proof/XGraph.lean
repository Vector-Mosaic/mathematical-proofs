import XNumeric

/-!
# Exhaustion of the directed four-cycles

The computation takes place in the kernel. The vertices and edges are
evaluated from their defining equations. The list of five cycles is used
only as a proposed list to cover the closed walks, including any with
repeated vertices.
-/

noncomputable section
namespace PrimeTwists.Marked11

namespace Enumeration

private instance (A B C D : Vertex) : Decidable (Wheel A B C D) := by
  unfold Wheel; infer_instance

private instance (A B C D : Vertex) : Decidable (Listed A B C D) := by
  unfold Listed; infer_instance

def residues := List.range 103

theorem contains (x : R) : x.val ∈ residues := List.mem_range.mpr (ZMod.val_lt x)

def equation (a b : ℕ) : ℕ :=
  b^2*a^2 + neg ((1 + neg (3*b) + 4*b^2)*a) + b^3

def possible (a : ℕ) : List Pair :=
  (residues.filter (fun b => a != 0 && a != 1 && b != 0 && b != 1 && a != b &&
    code (equation a b) == 0)).map (fun b => (a,b))

theorem mem_possible {u : Vertex} (hv : valid u.1 u.2) : num u ∈ possible u.1.val := by
  obtain ⟨ha,ha',hb,hb',hn,h⟩ := hv
  have eq : code (equation u.1.val u.2.val) = 0 := by
    rw [code, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simpa only [equation, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, neg_eq,
      ZMod.natCast_zmod_val, Nat.cast_one, Nat.cast_ofNat, sub_eq_add_neg] using h
  refine List.mem_map.mpr ⟨u.2.val,List.mem_filter.mpr ⟨contains _,?_⟩,rfl⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨by simpa using ha,fun he => ha' (ZMod.val_injective _ (he.trans (by decide +kernel : 1 = (1:R).val)))⟩,by simpa using hb⟩,
    fun he => hb' (ZMod.val_injective _ (he.trans (by decide +kernel : 1 = (1:R).val)))⟩,fun he => hn (ZMod.val_injective _ he)⟩,eq⟩

def next (u : Pair) : List Pair :=
  (residues.filter (fun e => qPoly u e == 0)).map (step u)

theorem to_next {u v : Vertex} (h : edge u v) : num v ∈ next (num u) := by
  obtain ⟨e,he,rfl⟩ := h
  refine List.mem_map.mpr ⟨e.val, List.mem_filter.mpr ⟨contains _,?_⟩,?_⟩
  · have hz := poly_eq (num u) e.val
    rw [red_num, ZMod.natCast_zmod_val, he, ZMod.natCast_eq_zero_iff] at hz
    simpa only [beq_iff_eq, qPoly, code, Nat.mod_mod] using Nat.mod_eq_zero_of_dvd hz
  · have hs := step_eq (num u) e.val
    rw [red_num, ZMod.natCast_zmod_val] at hs
    rw [← hs, step_small]

def check (u : Pair) : Bool :=
  (next u).all fun v => (next v).all fun w => (next w).all fun x =>
    (next x).all fun y => decide (y ≠ u ∨ Listed (red u) (red v) (red w) (red x))

theorem correct {A B C D : Vertex} (ha : check (num A) = true)
    (h : edge A B) (i : edge B C) (j : edge C D) (k : edge D A) : Listed A B C D := by
  simp only [check, List.all_eq_true, decide_eq_true_eq] at ha
  simpa only [red_num] using (ha _ (to_next h) _ (to_next i) _ (to_next j) _ (to_next k)).resolve_left
    (fun hf => hf rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem certificate :
    residues.all (fun a => (possible a).all check) = true := by decide +kernel

theorem cycle {A B C D : Vertex} (hA : valid A.1 A.2)
    (h : edge A B) (i : edge B C) (j : edge C D) (k : edge D A) : Listed A B C D := by
  apply correct _ h i j k
  have t := List.all_eq_true.mp certificate A.1.val (contains A.1)
  exact List.all_eq_true.mp t (num A) (mem_possible hA)

#print axioms cycle
end Enumeration
end PrimeTwists.Marked11
