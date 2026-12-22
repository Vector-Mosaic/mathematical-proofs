"""Check the finite flag ranks, determinant identities, and §7 exponents."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations

vertices = range(16)
pairs = [x for x in vertices if x.bit_count() == 2]
flags = [1, 2, 4, 8]
def neighbours(x):
    return {x} | {x ^ i for i in flags}

for x in vertices[1:]:
    rank = len(neighbours(0) | neighbours(x))
    assert rank == [0, 8, 8, 10, 10][x.bit_count()]
rows = [[Q(bool(i & j)) for j in pairs] for i in flags]
rows.append([Q(1)]*6)
def rank(rows):
    basis = {}
    for vec in rows:
        for j in sorted(basis):
            vec = [x - vec[j]*y for x, y in zip(vec, basis[j])]
        if any(vec):
            j = next(i for i, x in enumerate(vec) if x)
            basis[j] = [x/vec[j] for x in vec]
    return len(basis)
assert rank(rows[:-1]) == rank(rows) == 4

# Each matrix entry is a list of monomials in a polynomial ring over Z.
# Repetition encodes a positive coefficient. Permutations supply the signs.
def det(matrix):
    I = range(len(matrix))
    p = defaultdict(int)
    for pi in permutations(I):
        a = (-1)**sum(pi[i] > pi[j] for i,j in combinations(I, 2))
        terms = [()]
        for i in I:
            terms = [u+v for u in terms for v in matrix[i][pi[i]]]
        for mon in terms:
            p[tuple(sorted(mon))] += a
    return {m: c for m,c in p.items() if c}

# Edge variables are indexed by two-bit masks; triple variables by their
# three-bit masks, t by 15 and shear variables by 16 plus the slot bit.
full = 15
def matrix(flip):
    return [[[(flip ^ i ^ j,)] if i != j else [] for j in flags]
            for i in flags]
M = matrix(full)
assert det(M) == det(matrix(0)) and len(det(M)) == 6

def border(sheared):
    # Expand each entry after the actual multilinear basis change.
    def entry(I):
        terms = []
        for J in vertices:
            if J & ~I or J.bit_count() < 2:
                continue
            if sheared or J == I:
                terms.append((J,) + tuple(16+i for i in flags if (I^J)&i))
        return terms
    n = [entry(full ^ i) for i in flags]
    return [row + [x] for row,x in zip(M,n)] + [n + [2*entry(full)]]

lhs = det(border(False))
assert lhs and lhs == det(border(True))
delta = Q(1,2)/Q(1499,1000) - Q(1,3)
assert delta == Q(1,4497)
sig, eta = delta/8, delta/4
a = Q(1,3) + sig
assert a + 2*eta < Q(1,3) + delta
assert 5*a < Q(196,100) and a < Q(49,100)
for u,v in [(1,13+sig),(2,10+sig),(1,12),(3,7+sig),(2,9),(5,0)]:
    assert u + v*a < 16*a
print("Ranks, complementary Hessian, shear determinant and exponents verified.")
print("Border determinant monomials:", len(lhs), "eta:", eta)
