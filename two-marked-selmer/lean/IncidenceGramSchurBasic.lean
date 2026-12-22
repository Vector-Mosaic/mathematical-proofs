import IncidenceGram

/-! # Integer coefficients for the two Schur-complement equations

For rows `u,v`, `delta` is the determinant of their Gram matrix. Both projection
coefficients `alpha` and `gamma` are multiplied by this determinant. Thus `D0`
is the orthogonal-complement pairing multiplied by the same determinant.

We clear the two unknown coefficients of the shift simultaneously by
`dot u u ^ 2`. This gives at most two possible *integer* pairs, whether or not
the quadratic equation of the shift splits over the rationals. -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

def delta (u v : Row) : ℤ := dot u u * dot v v - dot u v ^ 2

def alpha (u v z : Row) : ℤ := dot v v * dot z u - dot u v * dot z v

def gamma (u v z : Row) : ℤ := dot u u * dot z v - dot u v * dot z u

def D0 (u v z t : Row) : ℤ :=
  delta u v * dot z t - alpha u v z * dot u t - gamma u v z * dot v t

def D (u v z t : Row) : ℤ := dot u u ^ 2 * D0 u v z t

def C (u v w : Row) (l : ℤ) (z : Row) : ℤ := D u v w z - l * gamma u v z

def E (u v : Row) (l : ℤ) (z : Row) : ℤ := 2 * l * alpha u v z

def target (u v w : Row) (l m : ℤ) : ℤ := -l * alpha u v w + m * dot u v

def offset (_u v : Row) (m : ℤ) : ℤ := -m * dot v v

/-- The leading three-row determinant gives this monic equation for
`n = dot u u * λ`. -/
def Root (u v w : Row) (n : ℤ) : Prop :=
  n ^ 2 + 2 * gamma u v w * n = dot u u * D0 u v w w

/-- Both roots when the equation splits. Otherwise use the projection
sending `λ` to `1` and determine the image of `λ²` from the equation. -/
def pairs (u v w : Row) : Finset (ℤ × ℤ) := by
  classical
  exact if h : ∃ n, Root u v w n then
    let n := h.choose
    let n' := -2 * gamma u v w - n
    {(dot u u * n, n ^ 2), (dot u u * n', n' ^ 2)}
  else
    {(dot u u ^ 2, dot u u * (D0 u v w w - 2 * gamma u v w))}

theorem pairs_card (u v w : Row) : (pairs u v w).card ≤ 2 := by
  classical
  unfold pairs
  split
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

end TwoMarked.Incidence.Gram.Schur
