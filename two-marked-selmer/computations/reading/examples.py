"""Two small, independent examples at p = 5. Run with python3 -B examples.py."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

p = 5


def det(rows):
    """Expand along the first row, in dimensions at most four."""
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]))


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def J(v):
    a, b, c, d = v
    return d, -c, -b, a


def projected():
    # The two lines have shortest squared lengths five, since 2² = -1 mod 5.
    x, y = 2, -2
    assert 1+x*x == 1+y*y == p
    L = (1, y, x, x*y)
    # Check the polynomial identity on a unisolvent grid for bidegree (2,2).
    for X, Y in product((-1, 0, 1), repeat=2):
        z = (1, Y, X, X*Y)
        a, b = 1 + X*Y, X - Y
        assert det([(a, b), (-b, a)]) == dot(z, z) == (1+X*X)*(1+Y*Y)
        assert dot(z, J(z)) == 0
    assert dot(L, L) == 25 and (2*x*(1+y*y), 2*y*(1+x*x)) == (20, -20)
    a, b = 1+x*y, x-y
    assert ((-3*a+4*b, b-2*a), (2*a-b, a)) == ((25, 10), (-10, -3))
    assert (-3*y+4, -3*x-4) == (10, -10)
    # The three congruences already attain every target on a + bX + cY.
    assert len({((a+b*x+c*y) % 25, b, c)
                for a, b, c in product(range(25), range(5), range(5))}) == p**4

    V = [(1, -2, 2, 1), (2, 1, -1, 2), (1, 3, 2, 1), (-3, 1, -1, 2)]
    assert all(all((a - v[0]*b) % p == 0 for a, b in zip(v, L)) for v in V)
    assert abs(det(V)) == p**3
    # Centre each nonzero residue class coordinate by coordinate.
    assert [sum(((k*a+2) % p-2)**2 for a in L) for k in range(1, p)] == [10]*4
    v = V[0]
    assert dot(v, v) == dot(v, J(v)) == 10 < p*p

    print(" m   t   v^T D v / 25")
    for m in range(-2, 3):
        # The pencil for m*f is D = 2m I + t J.
        shifts = [s for s in range(p)
                  if all((2*m*a + s*b) % p == 0 for a, b in zip(L, J(L)))]
        assert shifts == [(-2*m) % p]
        t, = shifts
        entries = [[2*m*dot(u, w) + t*dot(u, J(w)) for w in V] for u in V]
        assert all(n % 25 == 0 for row in entries for n in row)
        assert entries[0][0] == 20*m + 10*t == (50 if m > 0 else 0)
        print(f"{m:2}  {t:2}   {entries[0][0] // 25:2}")


def node():
    # For (a,b,r,s) = (4,10,-4,0), substitute X = z - 2 in the monic cubic.
    for z in range(4):
        X = z - 2
        assert (X+4)*X*(X-4) + (2*X+5)**2 == z**3 - 2*z*z + 25
    assert all((z**3 - 2*z*z + 25) % 7 for z in range(7))  # irreducible cubic

    # In the basis (1,z,z²), z³ = 2z² - 25 and W = 5w = z² - 2z.
    W = (0, -2, 1)

    def times_z(v):
        a, b, c = v
        return -25*c, a, b+2*c

    zW = times_z(W)
    assert zW == (-25, 0, 0)
    assert tuple(a-2*b for a, b in zip(times_z(zW), zW)) == (50, -25, 0)
    # Hence zw = -5 and w² = 2-z. Express (1,z,z²) in the basis (1,z,w).
    assert det([(1, 0, 0), (0, 1, 0), (0, 2, p)]) == p
    disc_z = -4*(-2)**3*25 - 27*25**2
    disc_w = -4*(-2)**3 - 27*5**2  # w³ - 2w - 5
    assert disc_z == p*p*disc_w == -25*643
    assert all(643 % k for k in range(2, isqrt(643)+1))
    print(f"disc Z[z] = {disc_z}, disc Z[w] = {disc_w}, index = {p}")


if __name__ == "__main__":
    projected()
    node()
