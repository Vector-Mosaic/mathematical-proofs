"""Exact arithmetic for the two worked examples of prime quadratic twists.

Run with Python 3.10 or later. Only the standard library is used.
The inputs are the equations derived in Sections 9 and 10. This checks
the arithmetic from those equations, including all five cycles in the
finite search. The CM and prime-transfer arguments are in the paper.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class K:
    """a + b sqrt(5) + c sqrt(-3) + d sqrt(-15), with rational entries."""
    a: Q
    b: Q = 0
    c: Q = 0
    d: Q = 0

    def __add__(self, other):
        if not isinstance(other, K):
            other = K(other)
        return K(self.a + other.a, self.b + other.b,
                 self.c + other.c, self.d + other.d)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, K):
            other = K(other)
        a, b, c, d = self.a, self.b, self.c, self.d
        e, f, g, h = other.a, other.b, other.c, other.d
        return K(a*e + 5*b*f - 3*c*g - 15*d*h,
                 a*f + b*e - 3*(c*h + d*g),
                 a*g + c*e + 5*(b*h + d*f),
                 a*h + d*e + b*g + c*f)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, K):
            return self * Q(1, other)
        a, b, c, d = other.a, other.b, other.c, other.d
        adj = K(a, -b, c, -d) * K(a, b, -c, -d) * K(a, -b, -c, d)
        norm = adj * other
        require(norm == K(norm.a) and norm.a != 0, "division in K")
        return (self * adj) * Q(1, norm.a)


def level32():
    # Put s = u+v. The two roots of s^2+9s+24=0 give the two
    # values of s. For each, use both roots of (u-v)^2=s^2+4s+32.
    def image(u, v):
        x = v / 4
        y = (v+4)*v*(u-4) / (8*u*(u+4))
        require(y*y == x*x*x-x, "point off the level-32 target")
        return x, y

    seen = set()
    for i, j in product([-1, 1], repeat=2):
        a, b = K(0, i), K(0, 0, j)
        s, diff = (a*b-9)/2, (5*a-b)/2
        u, v = (s+diff)/2, (s-diff)/2
        seen.add((u, v))
        require(u != v and u*v*v == (u+4)*(u+4)
                and v*u*u == (v+4)*(v+4), "two-cycle")
        x, y = image(u, v)
        X, Y = image(v, u)
        slope = (y+Y)/(x-X)
        r = slope*slope-x-X
        t = slope*(x-r)-y
        require(r == K(Q(5, 4)) and t in (3*a/8, -3*a/8), "chord")
        require(5*r == K(Q(25, 4)) and 5*a*t in
                (K(Q(75, 8)), K(Q(-75, 8))), "twist by 5")
    require(len(seen) == 4, "distinct ordered pairs")
    print("Level 32    All four ordered pairs give x(P-Q) = 5/4.")
    print("            The twist by 5 gives (25/4, +/-75/8).")


# Section 10. The next block is the finite graph calculation in the paper.
# The formula for div extends to denominator zero only in this enumeration.
p = 103
R = range(p)
def div(x, y):
    return x * pow(y, p-2, p) % p

@lru_cache(None)
def step(v):
    a, b = v
    L = div(b*a*a, 1-a)
    B = div(a-L, 2)
    A = div(B*B, L) - 1
    out = []
    for e in R:
        if (e**3 + A*e*e + B*e + div(L, 4)) % p:
            continue
        t = 3*e*e + 2*A*e + B
        def f(x):
            return (x + div(t, x-e)) % p
        def g(x):
            return div(f(x)-f(0), f(1)-f(0))
        out.append((g(a), g(b)))
    return out

V = [(a, b) for a in R for b in R if len({0,1,a,b}) == 4
     and (b*b*a*a - (1-3*b+4*b*b)*a + b**3) % p == 0]
cycles = set()
for u in V:
    for v in step(u):
        for w in step(v):
            for z in step(w):
                if u in step(z):
                    t = (u, v, w, z)
                    cycles.add(min(t[i:]+t[:i] for i in range(4)))


def image11(pair):
    a, b = pair
    require(b != 1 and (b*b*a*a-(1-3*b+4*b*b)*a+b**3) % p == 0,
            "inadmissible marking in a cycle")
    v = (2*b*b*a-1+3*b-4*b*b)*pow(1-b, -1, p) % p
    x, y = (36*(1-b)-12) % p, 108*v % p
    require((y*y-x**3+432*x-8208) % p == 0, "point off the curve")
    return x, y


def add(P, Q):
    # Short Weierstrass addition over F_103. None denotes infinity.
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and (y+v) % p == 0:
        return None
    if P == Q:
        m = (3*x*x-432) * pow(2*y, -1, p) % p
    else:
        m = (v-y) * pow(u-x, -1, p) % p
    z = (m*m-x-u) % p
    return z, (m*(x-z)-y) % p


def neg(P):
    return None if P is None else (P[0], -P[1] % p)


def level11():
    require(((-4)*(-432)**3-27*8208**2) % p != 0, "bad reduction")
    require(all((x**3-432*x+8208) % 5 for x in range(5)), "root mod 5")
    require((len(V), len(cycles)) == (115, 5), "graph counts")
    print("Level 11    115 initial markings and 5 cycles up to rotation.")
    print("            Markings                    Differences and sum in F_103")
    signs = []
    for cycle in sorted(cycles):
        A, B, C, D = map(image11, cycle)
        U, W = add(A, neg(B)), add(C, neg(D))
        S = add(U, W)
        require(S in [(100, 1), (100, 102)], "alternating sum")
        multiples = [None]
        for i in range(30):
            multiples.append(add(multiples[-1], S))
        require(multiples[5] in [(35, 4), (35, 99)], "five times the sum")
        require(multiples[15] == (75, 0), "triple of reduced point")
        require([i for i in range(1, 7) if multiples[5*i] is None] == [6],
                "order of reduced point")
        signs.append(1 if S[1] == 1 else -1)
        print(" ", cycle, U, W, S)
    require(signs == [1, -1, -1, -1, 1], "signs in table")
    x, y = Q(537, 4), Q(-26109, 8)
    require(y*y == x**3-432*13**2*x+8208*13**3, "point on twist by 13")
    print("            Every reduced genus sum has order 6 and triple (75,0).")
    print("            (537/4, -26109/8) lies on the twist by 13.")


if __name__ == "__main__":
    level32()
    level11()
