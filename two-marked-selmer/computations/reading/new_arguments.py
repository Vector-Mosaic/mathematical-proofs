"""Exact algebra and exponent checks for the two shorter written arguments.

Use Python 3.10+ with assertions enabled. The archived check modules supply
the rational polynomial arithmetic and the enclosures of elementary functions.
No Lean proof or analytic theorem is invoked by this script.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

archive = Path(__file__).resolve().parents[1] / "formal"
sys.dont_write_bytecode = True
sys.path.insert(0, str(archive))
from identities import ZERO, Poly, delta, det, disc4, equal
from packing_constants import enclose_log, sphere_exponent
from finite import seed


def coordinate_change():
    a, b, r, s, x, t, u, l = (
        Poly({ZERO[:i] + (1,) + ZERO[i+1:]: 1}) for i in range(8))
    h = -r - s
    d = s - h

    def invariant(a, b, r, s):
        return (-2*a, a*a-6*r, 2*(r+2*s), 2*a*r-4*b)

    c = invariant(a, b, r, s)
    c2, c4, c4p, c6 = c
    # Each equation holds identically as a polynomial over Q.
    y = -t*(x-r)
    residual = x*x + (r-t*t+a*t)*x + r*t*t + b*t + s*h
    equal(y*y+(a*x+b)*y-(x-r)*(x-s)*(x-h), -(x-r)*residual)
    quartic = t**4 + c2*t**3 + c4*t**2 + c6*t + d*d
    z = 2*x + r - t*t + a*t
    equal(z**2 - quartic, 4*residual)
    equal((t*u+d)**2-quartic, t*(u*(t*u+c4p)-t**3-c2*t**2-c4*t-c6))
    equal(disc4(1, c2, c4, c6, d**2), 256*delta(a, b, r, s))

    aa = -c2*Q(1, 2)
    rr = (aa**2-c4)*Q(1, 6)
    ss = c4p*Q(1, 4)-rr*Q(1, 2)
    bb = (2*aa*rr-c6)*Q(1, 4)
    for recovered, original in zip((aa, bb, rr, ss), (a, b, r, s)):
        equal(recovered, original)

    weights = (2, 4, 4, 6)
    scaled = invariant(a*l**2, b*l**6, r*l**4, s*l**4)
    for f, g, n in zip(c, scaled, weights):
        equal(g, f*l**n)
    equal(det([[f.diff(i) for i in range(4)] for f in c])**2, 192**2)
    equal(delta(a*l**2,b*l**6,r*l**4,s*l**4), l**24*delta(a,b,r,s))
    assert sum(weights) == 16 and delta(0, 1, -1, 0) == 37
    # The ordered label in both the guide and the short proof.
    assert invariant(1, 4, -1, 0) == (-2, 7, -2, -18)
    assert disc4(1, -2, 7, -18, 1) == 256 * (-6691)
    seed()  # independently enumerates the two reductions at 5 and 7
    # The test used in §§3.1 and 4, with no excluded polynomial locus.
    d, e = r-s, -r-2*s
    equal(delta(a,-a*s,r,s),(d*e)**2*((4*(e-d)-a*a)**2-16*a*a*d))
    for p in (5, 7, 11, 13, 17, 19, 23):
        sq = {z*z%p for z in range(p)}
        labels, images = set(), set()
        for A, R, S in product(range(1,p),range(p),range(p)):
            if (R-S)%p in sq or (R+2*S)%p == 0:
                continue
            B = (-A*S)%p
            assert delta(A,B,R,S)%p
            labels.add((A,B,R,S))
            images.add(tuple(u%p for u in invariant(A,B,R,S)))
        assert len(images) == len(labels) == (p-1)**3//2
    print("Tangent discriminant and exact label counts at all primes from 5 through 23")
    # An embedding list has distinct values and starts with the identity.
    tails = list(permutations(range(1, 4)))
    assert [len({(0,) + t[:d-1] for t in tails}) for d in range(1,5)] == [1,3,6,6]
    print("D4 change of variables, inverse, degrees, Jacobian and discriminant passed")


def vertices():
    # Section C. Homogeneity reduces the convex upper bound to b,c <= 1.
    # Each row represents a linear inequality v dot (a,b,c) <= z.
    faces = [((-1,0,0),0), ((0,-1,0),0), ((0,0,-1),0),
             ((-2,1,0),0), ((0,1,-2),0), ((1,-2,1),0),
             ((0,1,0),1), ((0,0,1),1)]
    corners = set()
    for triple in combinations(faces, 3):
        mat = [list(x) for x, _ in triple]
        rhs = [z for _, z in triple]
        denom = det(mat)
        if not denom:
            continue
        sol = tuple(Q(det([row[:j] + [q] + row[j+1:]
                           for row, q in zip(mat, rhs)]), denom) for j in range(3))
        if all(sum(c*x for c,x in zip(v,sol)) <= z for v,z in faces):
            corners.add(sol)
    rates = []
    for a, b, c in sorted(corners):
        u = (-a, a-b, b-c, c)
        assert sum(u) == 0 and list(u) == sorted(u)
        E = 2*u[0]+sum(max(0,x+y) for x,y in combinations_with_replacement(u,2))
        assert E == 2*max(a, b, c, c-a+max(b,c))
        rates.append(E)
    assert max(rates) == Q(10,3) < 4
    print("Rank-four lattice convex bound on", len(corners), "vertices, maximum", max(rates))

    # Check the new product formula separately on rational lengths.
    tested = 0
    for i, j, k in combinations_with_replacement(range(-7, 8), 3):
        if i+j+k > -k:
            continue
        s = [Q(2)**a for a in (i,j,k,-i-j-k)]
        assert s == sorted(s) and prod(s) == 1
        a, b, c, d = s
        tau = max(d, c*d)
        loss = a*a*prod(max(1,u*v) for u,v in combinations_with_replacement(s,2))
        assert loss == max(1/a,tau,a*d*tau)**2
        assert loss**3 <= tau**10
        tested += 1
    print("Paired products in the projection bound,", tested, "lattice shapes")


def widths():
    # Section E. Compute from the eight widths before pairing them.
    tested = 0
    for K in map(Q,(1,2,3,4,8,16)):
        R = K*K
        scales = sorted(set([Q(2)**i for i in range(10) if 2**i <= R] + [R,K]))
        for z,y,x in combinations_with_replacement(scales,3):
            ws = [x*y*z,x*y/z,x*z/y,max(x/(y*z),y*z/x)]
            assert ws == sorted(ws,reverse=True) and ws[-1] >= 1
            v = prod(max(1,w/K) for w in ws)/(x*y)**2
            limit = max(1/(x*y)**2,1/K,(x/(R*y))**2,(z/R)**2)
            assert v == max(1/(x*y)**2,z/(K*x*y),1/K**2,x*z/(K**3*y),
                            (x/(R*y))**2,(z/R)**2) <= limit
            for lam in sorted(set((1/K, 2/(K+1), Q(1), K, 2*K))):
                direct = prod(max(1,lam*x**i*y**j*z**k)
                              for i,j,k in product((-1,1),repeat=3))
                assert direct <= (x*y)**2 * lam**8 * max(1,K/lam)**4 * limit
                tested += 1
    print("Eight-width estimate,", tested, "rational choices")


def heights():
    log2_lower, _ = enclose_log(Q(2))
    rank = Q(15,4)
    assert Q("0.28")*Q("9.1") < rank*log2_lower
    t, err = Q(1,4), Q(1,250)
    sep = Q("1.24")
    assert (1+t-err)*(1-err) > sep
    costs = []
    for R2, c, lim, rate in [(Q(1),Q("0.38"),24,Q("0.18")),
                             (Q(3,4),Q("0.175"),125,Q("0.048"))]:
        assert 1-sep/(2*R2) <= c
        # v = ((1-c^2)^(-1/2)-1)/2 < 1/lim.
        assert (1-c**2)*(1+Q(2,lim))**2 > 1
        lower, upper = sphere_exponent(c)
        assert 0 < lower <= upper < rate
        costs.append(t+rank*rate)
    assert costs == [Q("0.925"), Q("0.43")]
    assert sum(costs) < Q("1.4")
    print("Individual height exponents", *costs, "sum", sum(costs))


def budgets():
    # The short proof tests all primes through P, then uses the
    # complete-box bound to sqrt(X) and the weighted label estimate.
    cutoff = Q(1,2)
    assert 2*cutoff == 1 and cutoff/2 == Q(1,4)
    assert 24/(2*cutoff) == 24 and 15+(1-cutoff) < 16
    # The more explicit proof also gives an elementary count of short
    # equations up to field discriminant H^7 via trace-zero integers.
    def fields(s):
        return max(s, 2+s*Q(5,6), 4+s/2)
    assert fields(Q(7)) == Q(47,6) < 8-Q(1,7)
    rho = Q(1,7*10**5)
    lo, mid, hi = Q("1.47"), Q("2.16"), Q("3.5")
    assert 16*Q(1,10**5) < 1
    assert 16*rho + lo/3-Q(1,2) < 0
    assert 12-2*lo <= Q("9.1")
    # The last two exponents of the projected count are monotone in t.
    margins = [1+Q("0.43")-lo+18*rho, Q("0.43")-8+mid*Q(7,2)]
    # Convex in t. A maximum occurs at an endpoint.
    margins += [-t+max(0,2*t-5)+Q("0.28")*(12-2*t) for t in (mid,hi)]
    margins += [Q("1.4")-8+fields(12-2*hi)]
    assert margins == [Q("-0.04")+18*rho,Q("-0.01"),Q("-0.0096"),
                       Q("-0.10"),Q("-0.1")]
    assert all(e < 0 for e in margins)
    print("Normalized exponents before epsilon losses", *margins)


if __name__ == "__main__":
    coordinate_change()
    vertices()
    widths()
    heights()
    budgets()
