"""Finite calculations in the worked example, using Python 3.10+.

The class group, descent and unit arguments are mathematical deductions
in the note. The script checks their explicit numerical inputs.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def F(w):
    return w**3 + 2*w**2 + 2*w - 15


def g(t):
    return t**3 + Q(1,4)*t**2 + t + 4


def quartic(t):
    return t**4 - 2*t**3 + 7*t**2 - 18*t + 1


def cubic_discriminant(a, b, c):
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def run():
    # The discriminants and change of generator.
    assert prime(6691)
    assert cubic_discriminant(2, 2, -15) == 16*cubic_discriminant(Q(1,4), 1, 4) == -6691
    # Polynomial identities (four or five values determine the indicated degrees).
    for u in map(Q, range(1, 6)):
        assert u**3 * F(-1-4/u) == -16*g(u)
        assert (u+1)*(u*u+u+1) == F(u)+16
        assert (-1-u*u+u)**2 - 4*(-u*u+4*u) == quartic(u)
    print("The field and elliptic discriminants equal -6691. Both change-of-generator identities hold.")

    roots5 = [i for i in range(5) if (4*i**3+i*i+4*i+16) % 5 == 0]
    assert roots5 == [1,2,3]
    # A single nonsquare difference rules out each possible double.
    assert [(x-e)%5 for x,e in zip((-1,0,1),roots5)] == [3,3,3]
    assert {x*x%5 for x in range(5)} == {0,1,4}
    # Independently enumerate doubles on Y² = (x−1)(x−2)(x−3).
    points = [(x,y) for x,y in product(range(5),repeat=2)
              if (y*y-(x-1)*(x-2)*(x-3))%5 == 0]
    doubles = {None}
    for x,y in points:
        if y == 0:
            continue
        slope = (3*x*x-12*x+11) * pow(2*y,-1,5) % 5
        u = (slope*slope + 6 - 2*x)%5
        doubles.add((u,(slope*(x-u)-y)%5))
    assert len(points)+1 == 8 and len(doubles) == 2
    for x in (-1,0,1):
        point = (x%5,((x+4)*3)%5)
        assert point in points and point not in doubles
    print("Modulo 5 the three differences are all 3. All eight points give only two doubles.")

    # A factor of a reducible monic quartic has degree at most two.
    assert all(quartic(t)%3 for t in range(3))
    for u,v,c,d in product(range(3),repeat=4):
        assert any(a%3 for a in (u+c+2,v+u*c+d-7,u*d+v*c+18,v*d-1))
    assert all((quartic(t)-(t-2)*(t**3-4))%7 == 0 for t in range(7))
    assert all((t**3-4)%7 for t in range(7))
    assert (256 * -6691) % 7
    print("The tangent quartic is irreducible modulo 3 and splits as 1+3 modulo 7.")

    # pi > 3.1 (already from an inscribed regular dodecagon).
    assert 8**2 * 6691 < (9*24*Q(31,10))**2
    primes = [p for p in range(2,24) if prime(p)]
    roots = {p: [r for r in range(p) if F(r)%p==0] for p in primes}
    assert roots == {2:[1],3:[0],5:[0,1,2],7:[],11:[7],13:[],
                     17:[5],19:[6,13,17],23:[]}
    assert all(6691%p for p in primes)
    # Modulo 2 the quotient by w+1 is w²+w+1, which has no linear root.
    assert [c%2 for c in (1,2,2,-15)] == [1,0,0,1]
    # At each pivot |N(w-u)| has one new degree-one prime to exponent
    # one and all other factors have already been cleared.
    known = {2}
    for p, us in [(5,[1,2]), (3,[0]), (11,[-4]), (17,[5]), (19,[-2,-6])]:
        new = set()
        for u in us:
            n = abs(F(u))
            assert u%p in roots[p] and n%p == 0 and n%(p*p) != 0
            new.add(u%p)
            n //= p
            for q in known:
                while n%q == 0:
                    n //= q
            assert n == 1
        assert len(new) == len(us)
        # With 3 split primes, the product relation supplies the third.
        # With 1 linear factor, the other factor is the unique quadratic.
        assert (len(roots[p]),len(new)) in ((3,2),(1,1))
        known.add(p)
    for p in primes:
        assert p in known or (not roots[p] and p**3 >= 24)
    # Rank 3, two roots of unity, and the norm of each rational unit
    # is its cube. The two norm classes -1 and 2 are independent.
    assert 2**(3+1)//4 == 4
    print("Every ideal needed below norm 24 is covered. The unit count gives 16/4 = 4.")


if __name__ == "__main__":
    run()
