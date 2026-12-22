# Two examples at \(p=5\)

## The shift in the rank-four lattice

Take \(x=2,\ y=-2\). The lines spanned by \((1,2)\) and \((1,-2)\)
are balanced. The squared length of any integral lift is divisible
by \(5\), and both displayed vectors have length \(\sqrt5\). Consider
\[
 f(X,Y)=\det\begin{pmatrix}1+XY&X-Y\\Y-X&1+XY\end{pmatrix}
       =(1+X^2)(1+Y^2).
\]
At the given pair, \((f,f_X,f_Y)=(25,20,-20)\). In the adapted bases,
adding twice the second column to the first and then subtracting twice
the second row from the first gives
\(\left(\begin{smallmatrix}25&10\\-10&-3\end{smallmatrix}\right)\).
The new upper left entry is \(-3(1+XY)+4(X-Y)\), with derivatives
\(10,-10\) at the pair.

Here \(L=(1,-2,2,-4)^t\) and \(A=2I\). On the Segre surface every
\(2I+tJ\) represents \(2f\). Since \(JL\equiv L\bmod5\), the condition
\((2I+tJ)L\equiv0\bmod5\) selects \(t=3\) in \([0,5)\).
A shortest vector of \(N=\mathbb ZL+5\mathbb Z^4\) is
\(v=(1,-2,2,1)^t\). Indeed, centring each coordinate in the four
nonzero classes \(kL\bmod5\) gives squared length ten in every case.
Although \(q(L)=0\), one has \(q(v)=5\). Thus the shortest vector
detects the shift which disappears on the surface.

For a small illustration of the count, the five forms \(jf\),
\(-2\le j\le2\), lie in the coefficient box of radius \(\sqrt5\).
They give all five shifts \(t\equiv-2j\bmod5\), but just two levels
\[
 v^t(2jI+tJ)v=20j+10t\in\{0,50\}.
\]
This example concerns the projected lattice alone. The displayed
determinant is reducible.

## The index contributed by a node

Take \((a,b,r,s)=(4,10,-4,0)\), so \(h=4\). In this case the
completed-square cubic is already integral. Translating \(x=z-2\) gives
\[
 g(x)=(x+4)x(x-4)+(2x+5)^2,\qquad
 g(z-2)=z^3-2z^2+25.
\]
The translated cubic has no root modulo \(7\), hence is irreducible.
Modulo \(5\) it is \(z^2(z-2)\). For a root \(z\) put
\(w=(z^2-2z)/5\). Then
\[
 zw=-5,\qquad w^2=2-z,\qquad w^3-2w-5=0 .
\]
Thus \(1,z,w\) is a basis of \(\mathbb Z[w]\), and replacing \(w\)
by \(z^2=2z+5w\) exhibits the index
\([\mathbb Z[w]:\mathbb Z[z]]=5\). In fact the two discriminants are
\(-643\) and \(-25\cdot643\), respectively. Since \(643\) is prime,
\(\mathbb Z[w]\) is the full ring of integers. The short generator
used in the general argument is \(\theta=36z-24\), which introduces
the additional index \(36^3\), coprime to \(5\).

---

Run `python3 -B examples.py` in this directory. The script also checks
all pairings on a basis of \(N\) and the image size \(5^4\) of the three
congruences defining the coefficient lattice. These are finite
illustrations of the two steps, independent of the asymptotic estimates.
