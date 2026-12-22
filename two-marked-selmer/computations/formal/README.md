# Computational companion to the two-marked mean

Run the complete set from this directory using CPython 3.10 or later. The checks use only the Python standard library. They need no network, credentials, earlier research files, or downloaded data.

```sh
python3 -B verify.py
```

The program exits with an error on a failed check and refuses to run with assertions disabled. Compare the output with the [reference transcript](expected.txt). The exact checks use integers and rational numbers throughout.

## What the programs establish

**[Polynomial identities](identities.py).** The indeterminates are \(a,b,r,s,x,y,w,z\) with \(h=-r-s\). This file expands polynomials using a sparse dictionary of coefficient and exponent tuples. It allows negative powers of \(y\) to eliminate \(b=\prod(x-r_i)/y-y-ax\) for the point-dependent array. Each identity is checked by requiring every coefficient of the difference to vanish.

* For each of the three flattenings of the two arrays in [Bhargava–Ho, §4, (16) and (17)](https://arxiv.org/pdf/2207.03309#page=15), the checks recover the determinant, two traces, matrix entries and characteristic polynomial, including the relative normalization \(-y\). The eigenvalue polynomial for the section has discriminant \(256\Delta\), with \(\Delta=16\operatorname{disc}(g)\) for the monic completed-square cubic \(g\).
* A determinant of twelve orbit directions and four label derivatives equals \(+48\) for the chosen order. Here tensor coefficients are in lexicographic bit order. The columns are the directions \(\operatorname{diag}(1,-1),E_{12},E_{21}\) in each consecutive slot, then the derivatives in \(a,b,r,s\). Only the absolute value matters.
* The program recomputes the four branch quartics of the section, the first quartic of the point array, the residual equation of the line through \(-Q\) and its derivative, the bidegree determinants and the simultaneous projected pencils. It also verifies the discriminant factorization in the ordinary-node example.
* For the first-slot flip, write \(x\) for the lifted node, \(D=\prod(r_i-x)\), and \(z_0=(ax+b)/2\). The shears have offsets \(x,z_0/(r_i-x)\). Multiplying the resulting coefficients by \(D\) gives \((r_i-x)g(x)\) at \(1jk\), \(z_0 g'(x)-a g(x)\) at \(234\), and \(z_0g(x)\) at \(1234\). The code verifies these identities directly and checks the cubic discriminant after translation. The use in a divisibility argument requires that \(D\) be a unit.

**[Logarithm enclosures](packing_constants.py) and [exponents](margins.py).** Integer square roots bracket each sine. The logarithm is bounded by a rational partial sum of the inverse hyperbolic tangent series and a geometric upper bound on the remainder. The entropy function is increasing in \(v=(1/\sin\theta-1)/2\). This checks the numerical substitutions in the estimates related to [Helfgott–Venkatesh, Proposition 3.7](https://arxiv.org/pdf/math/0405180#page=12) and [Bhargava et al., §5.1](https://arxiv.org/pdf/1701.02458#page=7). The bidegree estimate retains its negative exponents even with the stated allowance on the cap exponent. The distinguished range and final field cutoff are checked by exact arithmetic on the displayed inequalities. For the distinguished range the program evaluates the eight sign combinations at all four shape vertices. Convexity in the shape and piecewise affinity at each vertex reduce the check to finitely many values of the prime exponent.

**[Finite examples](finite.py).** For \(p=5,7,11,13,17\), enumerate all \(p^4\) label tuples. Compare the smooth tuples with the group law on every short model \(E/\mathbf F_p\). For \(N=\#E(\mathbf F_p)\), the expected number of labels is \((N-1)(N-2)\), counting ordered affine points with \(Q\ne-P\). The expected number spanning the two-dimensional quotient is \(6(N/4)^2\) for a split cubic and zero otherwise. The program tests every tuple against its exact short equation and rejects duplicate point pairs. It also checks the example of discriminant −6691 in §2 and the separate example requiring truncated exponents at 7.

| Prime | Smooth labels | Spanning labels | Nodal labels with distinct marked abscissas |
|---|---:|---:|---:|
| 5 | 496 | 30 | 24 |
| 7 | 2,052 | 132 | 108 |
| 11 | 13,300 | 870 | 660 |
| 13 | 26,352 | 1,722 | 1,224 |
| 17 | 78,592 | 5,112 | 3,168 |
| **Total** | **120,792** | **7,866** | **5,184** |

At each such nodal tuple, lift \(b\) modulo \(p^2\) to impose \(g(x)=0\bmod p^2\), and run the full distinguished transformation with two choices of lift for the double root. Across these 10,368 transformations the program checks integrality, the fixed slice coefficients, and covariance of all four quartics. Each quartic equality for a fixed example is checked at five distinct integers, sufficient for degree at most four in the affine coordinate.

**[Dual flags](dual_contact.py).** The program counts the radius-one constraints on the binary cube and computes the triple-incidence rank over the rationals. It expands the determinants of the complementary Hessian and its bordered extension under shear. The rational cutoff calculation includes the saving of $1/17988$ in the exponent of the prime range. The script works with the fixed algebraic identities. The dimensions of the exceptional loci require the argument in §7.

**[Local multiplicities](endpoint_cosets.py).** At 5 the program rotates a sample tensor in all four slots, then enumerates every lattice choice inside the Smith distance bounds from §5 for discriminant valuations zero through five. The three output columns give the valuation, number of compatible tuples tested, and number that preserve integrality. The expected latter counts are 1, 1, 2, 2, 3, 3. This test uses the individual distance bound but does not impose equal distances in advance. The general count is Lemma 6.4.

## Scope

The identities hold in the stated formal rings, subject to the correctness of these programs. The finite-field checks cover exactly the specified inputs. The entropy and endpoint calculations verify consequences of the stated inequalities. These checks leave the orbit interpretation, local and global mass arguments, lattice estimates, uniformity in the primes, and limiting Selmer mean to the mathematical proof. They do not compute an average Selmer size.
