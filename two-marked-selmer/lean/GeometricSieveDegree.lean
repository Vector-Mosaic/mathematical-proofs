import GeometricSievePencil

/-!
# Leading coefficient of the entire family of parallel pencils

Every entry has degree at most one, each determinant degree at most
two, each quartic coefficient degree at most four, and the discriminant
degree at most twenty-four. At each stage the top coefficient is
the same expression evaluated on the direction tensor.
-/

noncomputable section
open Polynomial
namespace TwoMarked.GeometricSieve

open Orbit QuarticGap SingularFlags
variable {R : Type} [CommRing R] {p q : R[X]} {a b : R} {m n : ℕ}

def Top (m : ℕ) (p : R[X]) (a : R) := p.natDegree ≤ m ∧ p.coeff m = a

lemma Top.add (h : Top m p a) (k : Top m q b) : Top m (p+q) (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 k.1), by rw [coeff_add, h.2, k.2]⟩

lemma Top.sub (h : Top m p a) (k : Top m q b) : Top m (p-q) (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 k.1), by rw [coeff_sub, h.2, k.2]⟩

lemma Top.mul (h : Top m p a) (k : Top n q b) : Top (m+n) (p*q) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),
    by rw [coeff_mul_add_eq_of_natDegree_le h.1 k.1, h.2, k.2]⟩

lemma Top.pow (h : Top m p a) (r : ℕ) : Top (r*m) (p^r) (a^r) :=
  ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left _ h.1),
    by rw [coeff_pow_of_natDegree_le h.1, h.2]⟩

lemma top_C (a : R) : Top 0 (C a) a := by simp [Top]

lemma Top.times (h : Top m p a) (r : ℕ) : Top m ((r:R[X])*p) ((r:R)*a) := by
  simpa only [zero_add, map_natCast] using (top_C (r:R)).mul h

lemma top_entry (a b : R) : Top 1 (C a + X * C b) b := by
  rw [mul_comm]
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)), by simp⟩

def TopQuad (P : Quad R[X]) (A : Quad R) := Top 2 P.a A.a ∧ Top 2 P.b A.b ∧ Top 2 P.c A.c

lemma top_leftQuad (B D : Mat R) (u v : R) :
    TopQuad (leftQuad (C.mapMatrix B + (X:R[X]) • C.mapMatrix D) (C u) (C v))
      (leftQuad D u v) := by
  have ht (x y : R) :
      Top 2 (slice (C.mapMatrix B + (X:R[X]) • C.mapMatrix D) (C x) (C y) (C u) (C v)).det
        (slice D x y u v).det := by
    have h (i j : Fin 2) :
        Top 1 (slice (C.mapMatrix B + (X:R[X]) • C.mapMatrix D) (C x) (C y) (C u) (C v) i j)
          (slice D x y u v i j) := by
      simp only [slice, unrow, Matrix.of_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        row, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, ← map_mul]
      exact (((((top_C _).mul (top_entry _ _)).add ((top_C _).mul (top_entry _ _))).add
        ((top_C _).mul (top_entry _ _))).add ((top_C _).mul (top_entry _ _)))
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have ha := ht 1 0
  have hb := ht 1 1
  have hc := ht 0 1
  simp only [map_zero, map_one] at ha hb hc
  exact ⟨ha,(hb.sub ha).sub hc,hc⟩

lemma TopQuad.mid {P Q T : Quad R[X]} {A B D : Quad R}
    (p : TopQuad P A) (q : TopQuad Q B) (t : TopQuad T D) :
    TopQuad (qmid P Q T) (qmid A B D) :=
  ⟨(q.1.sub p.1).sub t.1, (q.2.1.sub p.2.1).sub t.2.1, (q.2.2.sub p.2.2).sub t.2.2⟩

def TopQuartic (P : Q R[X]) (A : Q R) :=
  Top 4 P.a A.a ∧ Top 4 P.b A.b ∧ Top 4 P.c A.c ∧ Top 4 P.d A.d ∧ Top 4 P.e A.e

set_option maxHeartbeats 900000 in
lemma TopQuad.disc {P Q T : Quad R[X]} {A B D : Quad R}
    (p : TopQuad P A) (q : TopQuad Q B) (t : TopQuad T D) :
    TopQuartic (discrQuad P Q T) (discrQuad A B D) := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨d,e,f⟩ := q
  obtain ⟨g,h,i⟩ := t
  simp only [TopQuartic,discrQuad,mul_assoc]
  exact ⟨(d.pow 2).sub ((a.mul g).times 4),
    ((d.mul e).times 2).sub (((a.mul h).add (b.mul g)).times 4),
    ((e.pow 2).add ((d.mul f).times 2)).sub ((((a.mul i).add (b.mul h)).add (c.mul g)).times 4),
    ((e.mul f).times 2).sub (((b.mul i).add (c.mul h)).times 4),
    (f.pow 2).sub ((c.mul i).times 4)⟩

lemma top_firstQuartic (B D : Mat R) :
    TopQuartic (firstQuartic (C.mapMatrix B + (X:R[X]) • C.mapMatrix D)) (firstQuartic D) := by
  have a := top_leftQuad B D 1 0
  have b := top_leftQuad B D 1 1
  have c := top_leftQuad B D 0 1
  simp only [map_zero, map_one] at a b c
  exact a.disc (a.mid b c) c

set_option maxHeartbeats 3000000 in
lemma TopQuartic.disc_top {P : Q R[X]} {A : Q R} (h : TopQuartic P A) :
    Top 24 (disc P) (disc A) := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [disc, mul_assoc]
  have h0 := ((a.pow 3).mul (e.pow 3)).times 256
  have h1 := ((a.pow 2).mul (b.mul (d.mul (e.pow 2)))).times 192
  have h2 := ((a.pow 2).mul ((c.pow 2).mul (e.pow 2))).times 128
  have h3 := ((a.pow 2).mul (c.mul ((d.pow 2).mul e))).times 144
  have h4 := ((a.pow 2).mul (d.pow 4)).times 27
  have h5 := (a.mul ((b.pow 2).mul (c.mul (e.pow 2)))).times 144
  have h6 := (a.mul ((b.pow 2).mul ((d.pow 2).mul e))).times 6
  have h7 := (a.mul (b.mul ((c.pow 2).mul (d.mul e)))).times 80
  have h8 := (a.mul (b.mul (c.mul (d.pow 3)))).times 18
  have h9 := (a.mul ((c.pow 4).mul e)).times 16
  have h10 := (a.mul ((c.pow 3).mul (d.pow 2))).times 4
  have h11 := ((b.pow 4).mul (e.pow 2)).times 27
  have h12 := ((b.pow 3).mul (c.mul (d.mul e))).times 18
  have h13 := ((b.pow 3).mul (d.pow 3)).times 4
  have h14 := ((b.pow 2).mul ((c.pow 3).mul e)).times 4
  have h15 := (b.pow 2).mul ((c.pow 2).mul (d.pow 2))
  exact (((((((((((((((h0).sub h1).sub h2).add h3).sub h4).add h5).sub h6).sub h7).add h8).add h9).sub h10).sub h11).add h12).sub h13).sub h14).add h15

theorem pencil_degree (B D : Mat R) :
    (pencil B D).natDegree ≤ 24 ∧ (pencil B D).coeff 24 = delta D :=
  (top_firstQuartic B D).disc_top

set_option maxHeartbeats 1200000 in
private lemma direction_disc_int : delta (direction ℤ) = 860672 := by
  have h : firstQuartic (direction ℤ) = ⟨-4,0,13,0,-8⟩ := by
    ext <;> norm_num [firstQuartic, discrQuad, qmid, leftQuad, quad, slice, unrow,
      row, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_four, coord, direction]
  rw [delta, h]
  norm_num [disc]

theorem direction_disc : delta (direction R) = 860672 := by
  simpa only [map_delta, direction_map, map_ofNat] using
    congrArg (Int.castRingHom R) direction_disc_int

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.pencil_degree
