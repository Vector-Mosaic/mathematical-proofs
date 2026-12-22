"""Exact identities in a sparse rational polynomial ring, with y invertible."""
from fractions import Fraction as Q
from itertools import product
from math import prod


# Tuples of exponents in a,b,r,s,x,y,w,z. Only y needs a negative power.
ZERO = (0,) * 8


class Poly(dict):
    def __add__(self, other):
        ans = self.copy()
        for powers, value in as_poly(other).items():
            ans[powers] = ans.get(powers, 0) + value
            if not ans[powers]:
                del ans[powers]
        return Poly(ans)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -c for k, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = as_poly(other)
        ans = {}
        for p, c in self.items():
            for q, d in other.items():
                v = tuple(i + j for i, j in zip(p, q))
                ans[v] = ans.get(v, 0) + c*d
        return Poly({k: c for k, c in ans.items() if c})

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            assert len(self) == 1
            (p, c), = self.items()
            return Poly({tuple(i*n for i in p): Q(c)**n})
        return prod([self] * n, start=as_poly(1))

    def diff(self, index):
        v = {}
        for p, c in self.items():
            if p[index]:
                q = list(p)
                q[index] -= 1
                v[tuple(q)] = c*p[index]
        return Poly(v)


def as_poly(c):
    if isinstance(c, Poly):
        return c
    assert isinstance(c, (int, Q))
    return Poly({ZERO: c}) if c else Poly()


def equal(lhs, rhs):
    difference = as_poly(lhs) - rhs
    assert not difference, next(iter(difference.items())) if difference else None


def transpose(M):
    return list(zip(*M))


def matmul(M, N):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(N)] for row in M]


def minor(M, i, j):
    return [row[:j] + row[j+1:] for row in M[:i] + M[i+1:]]


def det(M):
    if not M:
        return 1
    i = min(range(len(M)), key=lambda k: sum(bool(c) for c in M[k]))
    return sum((-1)**(i+j)*c*det(minor(M, i, j)) for j, c in enumerate(M[i]) if c)


def adj(M):
    return [[(-1)**(i+j)*det(minor(M, j, i)) for j in range(4)] for i in range(4)]


def gram(B):
    J = [[0, 0, 0, 1], [0, 0, -1, 0], [0, -1, 0, 0], [1, 0, 0, 0]]
    return matmul(matmul(J, transpose(B)), matmul(J, B))


def trace(M):
    return sum(row[i] for i, row in enumerate(M))


BITS = list(product(range(2), repeat=4))


def section(a, b, r, s):
    """Bhargava–Ho (17) with outer row and column, then inner row and column."""
    h = -r-s
    return dict(zip(BITS, (1, 0, 0, -r, 0, -s, -h, b, 0, 0, 0, 1, 0, 1, 1, a)))


def point_array(a, r, s, x, y):
    """Bhargava–Ho (16), before normalization."""
    h = -r-s
    return dict(zip(BITS, (y, 0, 0, 0, 0, 0, 0, 1, 0, -y, -y, r-x, -y, s-x, h-x, -a)))


def flatten(T, j):
    """Pair slot zero with slot j in the first coordinate."""
    order = [0, j] + [i for i in (1, 2, 3) if i != j]
    return [[T[tuple((v+u)[order.index(i)] for i in range(4))]
             for u in product(range(2), repeat=2)] for v in product(range(2), repeat=2)]


def evaluate(T, variables):
    return sum(c*prod(v[i] for i, v in zip(key, variables)) for key, c in T.items() if c)


def branch(T, j, w, z):
    """Contract one slot, then take the discriminant of the 2x2 determinant pencil."""
    B = flatten(T, j) if j else flatten(T, 1)
    def row(i):
        k, l = ((i, i+2) if j == 0 else (2*i, 2*i+1))
        return [w*u+z*v for u, v in zip(B[k], B[l])]
    A, D = row(0), row(1)
    def d(t):
        return t[0]*t[3] - t[1]*t[2]
    return (d([u+v for u, v in zip(A, D)]) - d(A) - d(D))**2 - 4*d(A)*d(D)


def jacobian(T):
    # Tangents H, E12, E21 in each sl_2, then derivatives in a,b,r,s.
    rows = []
    for v in BITS:
        row = []
        for j, i in enumerate(v):
            other = T[v[:j]+(1-i,)+v[j+1:]]
            row.extend(((1-2*i)*T[v], (1-i)*other, i*other))
        rows.append(row + [as_poly(T[v]).diff(k) for k in range(4)])
    return det(rows)


def disc4(a, b, c, d, e):
    I = 12*a*e - 3*b*d + c**2
    J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
    return (4*I**3-J**2)*Q(1, 27)


def delta(a, b, r, s):
    # 16 times the monic cubic discriminant after completing the square.
    A, B, C = a*a, 2*a*b-4*(r*r+r*s+s*s), b*b+4*r*s*(r+s)
    D = A*A*B*B - 16*B**3 - 4*A**3*C - 432*C*C + 72*A*B*C
    if isinstance(D, int):
        assert D % 16 == 0
        return D // 16
    return D*Q(1, 16)


def verify_algebra():
    a, b, r, s, x, y, w, z = (Poly({ZERO[:i]+(1,)+ZERO[i+1:]: 1}) for i in range(8))
    h = -r-s
    roots = (r, s, h)
    B = section(a, b, r, s)
    C = point_array(a, r, s, x, y)
    f = prod(x-j for j in roots)
    bq = f * y**-1 - y - a*x
    for T, scale, beta in ((B, 1, b), (C, -y, bq)):
        for j, (u, v, t) in enumerate(((s,h,r), (r,h,s), (r,s,h)), 1):
            M = flatten(T, j)
            equal(det(M), scale**2*(u-v))
            equal(trace(gram(M)), 2*a*scale)
            equal(trace(gram(adj(M))), 2*scale**3*(2*beta-a*t))
            G = gram(M)
            expected = ([[a,u-t,v-t,-2*(a*t+b)], [-1,0,0,t-v], [-1,0,0,t-u], [0,1,1,a]]
                        if T is B else
                        [[-a*y,y,y,-2*(t-x)], [-y*(v-x),0,0,-y], [-y*(u-x),0,0,-y],
                         [-2*y*y,y*(u-x),y*(v-x),-a*y]])
            for k,l in product(range(4), repeat=2):
                equal(G[k][l], expected[k][l])
            char = det([[z*(k == l)-G[k][l] for l in range(4)] for k in range(4)])
            equal(char, z**4 - 2*a*scale*z**3 + (a*a-6*t)*scale**2*z**2
                  + (2*a*t-4*beta)*scale**3*z + (u-v)**2*scale**4)
            if T is B:
                equal(disc4(1, -2*a, a**2-6*t, 2*a*t-4*b, (u-v)**2), 256*delta(a,b,r,s))
                L = [sum(c*m for c,m in zip(col, (w,1,w*x,x))) for col in transpose(M)]
                equal(L[0]*L[3]-L[1]*L[2], (x-t)*w*w+(a*x+b)*w-(x-u)*(x-v))
    J = as_poly(jacobian(B))
    equal(J**2, 48**2)
    print(f"Section invariants, scale -y, characteristic polynomial, Jacobian {J[ZERO]}")

    # Discriminants of all four determinant pencils.
    equal(branch(B,0,w,z), 4*w*prod(z-j*w for j in roots) + w**2*(a*z+b*w)**2)
    for i, (u,v,t) in enumerate(((r,s,h), (s,h,r), (h,r,s)), 1):
        equal(branch(B,i,w,z), (w**2+a*w*z-u*z**2)**2 + 4*z**2*(-u*w**2+b*w*z-v*t*z**2))
    X, Y = x + a*a*Q(1,12), y + (a*x+bq)*Q(1,2)
    A4 = a*bq*Q(1,2) - r*r-r*s-s*s - a**4*Q(1,48)
    m = w-a*z*Q(1,2)
    equal(branch(C,0,w,z), y**2*(m**4-6*X*m*m*z*z-8*Y*m*z**3-(3*X*X+4*A4)*z**4))
    pencils = [(1,x), (y,x-r), (-y-a*x-bq,x-s), (w,z)]
    equal(evaluate(section(a,bq,r,s), pencils), 0)
    # Determinant pencil at (w,1) in slot one, (z,1) in slot two.
    L = w**2 - a*w - 3*x
    e = f.diff(4)
    constant = e + (2*y+a*x+bq)*w - a*y
    line = (w-a)*z - y-a*x-bq
    residual = z*z - L*z + constant
    equal(prod(x+z-u for u in roots) - line*(line+a*(x+z)+bq), z*residual)
    equal(-residual.diff(6), 2*line+a*(x+z)+bq)
    coeff = [sum(c*m for c,m in zip(col, (w*z,w,z,1))) for col in transpose(flatten(C,1))]
    equal(coeff[0]*coeff[3]-coeff[1]*coeff[2],
          y*((r-x)*w-y)*z**2 + y*(w**2-a*w-2*r-x)*z - y*(w-a)-(s-x)*(h-x))
    equal(branch(C,0,w,1), y*y*(L*L - 4*constant))
    # The third cyclic pencil, viewed as a quadratic in z.
    pair = (w+z+a)*(h-w*z)-r*w-s*z+b
    M = [[sum(B[(k,i,j,l)]*c*d for i,c in enumerate((w,1)) for j,d in enumerate((z,1)))
          for l in range(2)] for k in range(2)]
    equal(det(M),-pair)  # Sign depends on the row convention.
    aa,bb,cc = -w,h-w*(w+a)-s,(w+a)*h-r*w+b
    equal(pair, aa*z**2+bb*z+cc)
    equal(bb**2-4*aa*cc,branch(B,1,w,1))
    equal(disc4(1,2*a,a*a-6*r,4*b-2*a*r,(s-h)**2), 256*delta(a,b,r,s))
    print("Four branch quartics, halving quartic, residual line and cyclic projected pencils")

    # Formal lower shears on the first-slot flip of B. Here x denotes
    # the lifted node, not the coordinate of Q. Clear denominators by D.
    Cstar = {(1-i,j,k,l): c for (i,j,k,l),c in B.items()}
    theta = (a*x+b)*Q(1,2)
    dist = (1,r-x,s-x,h-x)
    D = prod(dist)
    g = f+theta**2
    d = g.diff(4)
    c = 3*x+a*a*Q(1,4)
    equal(delta(a,b,r,s), 16*(c*c*d*d - 4*d**3 - 4*c**3*g - 27*g*g + 18*c*d*g))
    shifts = (x,theta,theta,theta)
    for key in BITS:
        # D times the coefficient with index key after the four shears.
        scaled = sum(val*prod(shifts[i] if key[i] > old[i] else dist[i]
                              for i in range(4))
                     for old,val in Cstar.items() if val and
                     all(small <= large for small,large in zip(old,key)))
        if sum(key) == 4:
            equal(scaled, theta*g)
        elif sum(key) == 3:
            if key[0]:
                equal(scaled, dist[key.index(0)]*g)
            else:
                equal(scaled, theta*d-a*g)
        elif not key[0]:
            equal(scaled, D*int(sum(key) == 2))
    print("Translated cubic discriminant and denominator-cleared shears")

    # Ordinary node model. The polynomial identity certifies a simple discriminant zero at u=0.
    u = x
    example = {v: (u if not sum(v) else int(sum(v) in (2,4))) for v in BITS}
    middle = u**2 - 6*u - 3
    equal(branch(example,0,w,z), 4*z**4 + middle*w*w*z*z + 4*u*w**4)
    equal(disc4(4,0,middle,0,4*u), 256*u*(u-9)**2*(u-1)**6)
    print("Node model and discriminant factorization")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    verify_algebra()
