"""Small-prime checks of the labeled cylinders and the distinguished transformation."""
from itertools import product
from collections import Counter

from identities import BITS, branch, delta, section


def add(P, Q, A, p):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    u, v = Q
    if x == u:
        if (y + v) % p == 0:
            return None
        m = (3*x*x + A)*pow(2*y, -1, p)
    else:
        m = (y-v)*pow(x-u, -1, p)
    z = (m*m-x-u) % p
    return z, (m*(x-z)-y) % p


def short_model(a, b, r, s, p):
    shift = a*a*pow(12, -1, p) % p
    c = a*b*pow(2,-1,p) - r*r-r*s-s*s
    A = (c - 3*shift**2) % p
    B = (b*b*pow(4,-1,p) + r*s*(r+s) - shift*c + 2*shift**3) % p
    def mark(x):
        return (x+shift) % p, (a*x+b)*pow(2,-1,p) % p
    return (A,B), tuple(map(mark, (r,s,-r-s)))


def labels(p):
    # Two independent enumerations, by short model with points and by label.
    expected = Counter()
    spans = Counter()
    groups = {}
    types = Counter()
    for A,B in product(range(p), repeat=2):
        if (4*A**3+27*B**2) % p == 0:
            continue
        points = {(x,y) for x,y in product(range(p),repeat=2)
                  if (y*y - x**3 - A*x - B) % p == 0}
        doubles = {add(P,P,A,p) for P in points} | {None}
        n = len(points)
        k = sum(y == 0 for x,y in points)
        types[k] += 1
        expected[A,B] = n*(n-1)
        assert len(doubles)*(k+1) == n+1
        if k == 3:
            spans[A,B] = 6*len(doubles)**2
        groups[A,B] = points,doubles
    assert types[3] == (p-1)*(p-2)//6 and types[0] == (p*p-1)//3
    actual = Counter()
    generate = Counter()
    seen = set()
    for a,b,r,s in product(range(p), repeat=4):
        model, marks = short_model(a,b,r,s,p)
        if delta(a,b,r,s) % p == 0:
            assert model not in groups
            continue
        A,B = model
        points,doubles = groups[model]
        P,Q,R = marks
        assert all(T in points for T in marks)
        PQ = add(P,Q,A,p)
        assert PQ and PQ == (R[0],-R[1] % p)
        key = (model,P,Q)
        assert key not in seen
        seen.add(key)
        actual[model] += 1
        if all(T not in doubles for T in marks):
            assert len({T[0] for T in marks}) == 3
            generate[model] += 1
    assert expected == actual and spans == generate
    return len(seen),sum(generate.values())


def seed():
    a,b,r,s = 1,4,-1,0
    assert delta(a,b,r,s) == -6691
    (A,B), (P,Q,R) = short_model(a,b,r,s,5)
    points = {(x,y) for x,y in product(range(5),repeat=2) if (y*y-x**3-A*x-B)%5 == 0}
    doubles = {add(T,T,A,5) for T in points} | {None}
    assert len(points) == 7 and len(doubles) == 2
    assert all(T not in doubles for T in (P,Q,R))
    assert add(P,P,A,5) == add(Q,Q,A,5) == ((2+pow(12,-1,5))%5,0)
    C = section(a,b,r,s)
    assert all(branch(C,0,1,x) % 7 for x in range(7))
    assert all(branch(C,i,x,1)%5 for i in (1,2,3) for x in range(5))
    print("Seed discriminant -6691, spanning marks modulo 5, irreducible cubic modulo 7")


def valuation_witness():
    # y^2 + x*y = x^3-x, y=7. Lift the simple root x=0 of x^3-8*x-49 at 7.
    x = 0
    modulus = 7
    for _ in range(4):
        f = x**3-8*x-49
        df = 3*x*x-8
        assert f % modulus == 0 and df % 7
        x += modulus * (-(f // modulus)*pow(df,-1,7) % 7)
        modulus *= 7
    assert (x**3-8*x-49) % modulus == 0
    assert x % 49 == 0 and x % 343 != 0
    (A,B), (P,_,_) = short_model(1,0,0,1,7)
    points = {(u,v) for u,v in product(range(7),repeat=2)
              if (v*v-u**3-A*u-B)%7 == 0}
    doubles = {add(T,T,A,7) for T in points} | {None}
    assert len(points) == 11 and P in points and P not in doubles
    assert len(doubles) == 3 and add(P,P,A,7) is None
    print("Valuation witness at 7 passes through modulus 7^5")


def distinguished(a,b,r,s,u,p):
    rr = r,s,-r-s
    modulus = p*p
    z = (a*u+b)*pow(2,-1,modulus) % modulus
    v = (u,) + tuple(z*pow(t-u,-1,modulus) % modulus for t in rr)
    assert delta(a,b,r,s) % modulus == 0
    C0 = section(a,b,r,s)
    C = {(1-i,j,k,l): entry for (i,j,k,l),entry in C0.items()}
    B = C.copy()
    # Apply the four lower shears directly to the 16 coefficients.
    for j,offset in enumerate(v):
        for key in BITS:
            if key[j]:
                B[key] += offset*B[key[:j]+(0,)+key[j+1:]]
    for key in BITS:
        e = 2-sum(key)
        if e < 0:
            assert B[key] % p**(-e) == 0
            B[key] //= p**(-e)
        else:
            B[key] *= p**e
        if key[0] == 0 and sum(key) != 3:
            assert B[key] == int(sum(key) == 2)
    assert B[1,0,0,0] == p
    for j in range(4):
        for x in range(-2,3):  # degree at most four
            assert p*p*branch(B,j,x,1) == branch(C,j,p*x+v[j],1)


def lifts(p):
    # Exhaust the mod-p nodal tuples with distinct abscissas. Hensel-lift b,
    # once per tuple, and also change the chosen double-root lift by p.
    count = 0
    for a,b,r,s in product(range(p),repeat=4):
        if len({r,s,(-r-s)%p}) != 3 or delta(a,b,r,s)%p:
            continue
        # f(x) = 4g(x) with g the completed-square cubic.
        def f(x):
            return 4*(x-r)*(x-s)*(x+r+s)+(a*x+b)**2
        def simple_node(x):
            df = 12*x*x + 2*a*(a*x+b) - 4*(r*r+r*s+s*s)
            return f(x)%p == df%p == 0 and (24*x+2*a*a)%p != 0
        roots = [u for u in range(p) if simple_node(u)]
        if not roots:
            continue
        u, = roots
        B = b - p*((f(u)//p)*pow(2*(a*u+b), -1,p) % p)
        for root in (u,u+p):
            distinguished(a,B,r,s,root,p)
        count += 1
    assert count
    return count


def verify_finite():
    seed()
    valuation_witness()
    for p in (5,7,11,13,17):
        smooth,spanning = labels(p)
        n = lifts(p)
        print(f"p={p:2d}  smooth labels {smooth:6d}  spanning {spanning:5d}  nodal labels {n:5d}  lifts {2*n:5d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    verify_finite()
