"""Rational enclosures of the entropy constants and exact endpoint checks."""
from fractions import Fraction as Q
from itertools import product
from packing_constants import certify, enclose_log, sphere_exponent


def rates():
    lower, upper = enclose_log(Q(2))
    lo, hi = sphere_exponent(Q(1,2))
    assert 0 < lo <= hi < lower
    certify("two-mark exponent", (2*lo/upper, 2*hi/lower), "0.802", "0.803")
    assert Q("0.803") < Q("0.81")
    certify("class exponent", (1/(6*(1-lo/upper)), 1/(6*(1-hi/lower))),
            "0.27843373", "0.27843376")
    D,cap = Q("0.2785"),Q("0.0551")
    assert Q("0.27843376") < D
    # Check the manuscript's upward-rounded constant with the full slack.
    assert sphere_exponent(Q(1,3))[1] < Q("0.136808")
    assert D * (Q("0.136808") + Q("0.0001")) / lower < cap
    return D,cap


def check_vertices(t0,t1):
    # On each side of t=5/2 the desired upper is affine. For each u
    # the objective is convex in t, so checking endpoints suffices.
    # The extra t=3 point also checks all the vertex formulas there.
    half = Q(1,2)
    for t in (t0,Q(5,2),Q(3),t1):
        B = (3-t)/2
        values = []
        for k in range(4):
            u = [half]*k + [0]*(3-k)
            obj = sum(max(0,sum(e*x for e,x in zip(signs,u))-B)
                      for signs in product((1,-1),repeat=3))
            values.append(obj - 2*u[0] - u[1] - u[2])
        assert values == [8*max(0,-B),1-4*B,half-2*B+4*max(0,-B),1-4*B]
        assert max(values) == max(0,2*t-5)


def verify_margins():
    D,cap = rates()
    t0,t1,t2 = Q("1.499"),Q("2.16"),Q("3.5")
    assert 1/(2*t0) - Q(1,3) == Q(1,4497)
    # Maxima of the two affine bidegree exponents.
    bidegree = [max(s*t+offset+cap*(12-2*t) for t in (t0,t1))
                for s,offset in ((-1,1),(Q(7,2),-8))]
    assert bidegree == [Q("-0.0029898"),Q("-0.016832")]
    print("Bidegree maxima -0.0029898 and -0.016832")
    check_vertices(t1,t2)
    distinguished = [-t+max(0,2*t-5)+D*(12-2*t) for t in (t1,t2)]
    assert distinguished == [Q("-0.02112"),Q("-0.1075")]
    print("Distinguished vertices pass, endpoint exponents -0.02112 and -0.1075")
    alpha = Q("0.81")*D
    fields = [i + 5*(s+alpha) for i,s in ((0,1),(2,Q(5,6)),(4,Q(1,2)))]
    assert fields == [Q("6.127925"),Q("6.127925")+Q(7,6),Q("7.627925")]
    assert max(fields) < 8
    print("Cubic fields, largest unnormalized exponent 7.627925 < 8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    verify_margins()
