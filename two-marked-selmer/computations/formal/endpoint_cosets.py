"""Exhaust the bounded Smith distances at a deliberately rotated ordinary node."""
from itertools import product

p = 5

def bases(d):
    if d == 0:
        yield ((1,0),(0,1))
        return
    n = p**d
    for x in range(n):
        yield ((1,x),(0,n))
    for x in range(0,n,p):
        yield ((x,1),(-n,0))

def rotate(A, g):
    return tuple(tuple(a*g[0][j]+b*g[1][j] for j in range(2)) for a,b in A)

def kron(A,B):
    return tuple(tuple(a*b for a in x for b in y) for x,y in product(A,B))

def pairs(i,j):
    return [kron(A,B) for A,B in product(slots[i], slots[j])]

def test(v):
    u = p**v if v else 2
    e = 256*u*(u-9)**2*(u-1)**6
    assert e % p**v == 0 and e % p**(v+1) != 0
    # The empty, pairs and full coefficients before the four basis changes.
    # Every odd coefficient vanishes. Flatten in slot order.
    counts = {}
    tried = 0
    for ds in product(range(v//2+1), repeat=4):
        if sum(ds)%2:
            continue
        den = p**(sum(ds)//2)
        x,y,z,w = ds
        right = rs[z,w]
        for A in ls[x,y]:
            tried += len(right)
            left = [(a*u+d,b+c,b+c,a+d) for a,b,c,d in A]
            for B in right:
                # Evaluate all 16 coordinates after transformation. Exit on the first failure.
                valid = True
                for a,b,c,d in left:
                    for i,j,k,l in B:
                        if (a*i+b*j+c*k+d*l)%den:
                            valid = False
                            break
                    if not valid:
                        break
                if valid:
                    counts[ds] = counts.get(ds, 0)+1
    assert counts == {(d,d,d,d):1 for d in range(v//2+1)}, counts
    print(v, tried, sum(counts.values()))

if __name__ == '__main__':
    gs = [((1,4),(2,9)), ((0,1),(-1,7)), ((2,3),(3,5)), ((1,2),(5,11))]
    assert all(a*d-b*c==1 for ((a,b),(c,d)) in gs)
    slots = {(i,d): [rotate(A,g) for A in bases(d)] for i,g in enumerate(gs) for d in range(3)}
    ls = {(d,e):pairs((0,d),(1,e)) for d,e in product(range(3),repeat=2)}
    rs = {(d,e):pairs((2,d),(3,e)) for d,e in product(range(3),repeat=2)}
    print("nu tested admitted")
    for v in range(6):
        test(v)
