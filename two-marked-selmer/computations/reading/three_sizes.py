"""Exact finite part of the split descent on the first two example pages.

Read the real and valuation arguments in the text for the completeness
of the search. Only the finite square-class arithmetic is performed here.
Use Python 3.10+ with assertions enabled.
"""
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit('Run with assertions enabled.')


def sf(n):
    assert n != 0
    b = 2
    while b*b <= abs(n):
        while n%(b*b) == 0:
            n //= b*b
        b += 1
    return n


def multiply(a,b):
    return tuple(sf(i*j) for i,j in zip(a,b,strict=True))


def pair(d,x,y):
    factors = [x+d,x,x-d]
    assert y*y == prod(factors)
    if y == 0:
        assert factors.count(0) == 1
        factors[factors.index(0)] = prod(u for u in factors if u)
    x1,x2,x3 = map(sf,factors)
    assert sf(x1*x2*x3) == 1
    return (x1,x2)


def rows(d,points,expected):
    identity = (1,1)
    marks = {identity, *(pair(d,x,0) for x in (-d,0,d))}
    assert marks == {identity,(2,-d),(d,-1),(2*d,d)} and len(marks)==4
    assert all(multiply(r,s) in marks for r,s in product(marks,repeat=2))
    lower = set(marks)
    # Enumerate the subgroup from the points without assuming independence.
    for x,y,raw,last in points:
        add = pair(d,x,y)
        assert add == raw
        orbit = {multiply(add,P) for P in marks}
        assert {p for p in orbit if p[0]==1} == {last}
        assert not (orbit & lower)
        lower |= {multiply(row,add) for row in lower}
    assert all(multiply(r,s) in lower for r,s in product(lower,repeat=2))
    # The real place and the valuation restrictions give the two lists.
    upper = set(product({1,2,d,2*d},{1,-1,d,-d}))
    if d == 5:
        # For A=1 and B=±5, local solubility would force x/5=-1 mod 5.
        # (x-5)/5 would then have to be a signed square unit.
        signed = {s*a*a%5 for s in (1,-1) for a in range(1,5)}
        assert (-1-1)%5 not in signed
        banned = {multiply((1,B),t) for B in (5,-5) for t in marks}
        assert len(banned)==8 and banned<=upper
        upper -= banned
    assert lower==upper and len(upper)==expected
    print('d = %2d    %d marked classes + %d extra sets of four = %d' %
          (d,len(marks),len(lower)//4-1,len(lower)))
    return len(lower)


if __name__=='__main__':
    rows(1,[],4)
    u=rows(5,[(-4,6,(1,-1),(1,-1))],8)
    v=rows(41,[(-9,120,(2,-1),(1,41)),(841,24360,(2,1),(1,-41))],16)
    assert u+v==2*12 and (u-4)+(v-4)==2*8
