# Split quadratic twists by a symmetric double Dirichlet series

The auxiliary twist in the prime argument has to split at a prescribed
finite set of places. This appendix derives the required nonvanishing
from the weight-two modularity data. The key is to compute one function
of two variables in two ways. The functional equations of the elliptic
twists control the order of vanishing at the origin. The pole of a
Dirichlet series detects squares on the diagonal. A comparison with the
second moment of the Fourier coefficients makes these two calculations
incompatible if all the required twists vanish.

The split nonvanishing statement is the weight-two real-discriminant case of [Bump, Friedberg and Hoffstein, theorem on pp. 543–544](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf#page=2). Their [§9, especially (9.6)–(9.9)](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf#page=74), already exploits two poles meeting at the central point. In their coordinates $s_{\rm BFH}=2+z$ and $u_{\rm BFH}=1/2+t$, the two polar denominators are $t+z$ and $t-z$.

The correction below is a normalization of the quadratic series of type $A_3$. See [Chinta and Gunnells, Example 3.7](https://arxiv.org/pdf/math/0604449v2#page=11), who [credit Fisher and Friedberg for the weighting](https://arxiv.org/pdf/math/0604449v2#page=4), and [Dunn, (3.4), (3.10)–(3.12)](https://arxiv.org/pdf/2007.07765v1#page=9) for the specialization to a modular form. Compare also [Dunn, Lemma 3.6](https://arxiv.org/pdf/2007.07765v1#page=16) for the symmetric-square residue. We use the local formulas away from the omitted primes for comparison. The continuation here follows directly from bounds for periodic twists, the functional equations on the two edges, and Cauchy estimates for Taylor coefficients throughout a strip.

## Statement and modularity hypothesis

Use the following hypothesis for rational elliptic curves given by short
Weierstrass equations. At the positive conductor $N=N_E$ there is a cusp
form $f$ of weight two on $\Gamma_1(N)$ with trivial diamond character.
In its expansion at infinity in $q=\exp(2\pi i z)$ the coefficient of
$q^n$ is $a_n=a_n(E)$ for every $n\ge1$, including all bad Euler
factors. Its normalized Fricke eigenvalue is $-\epsilon$,
where $\epsilon=w_E\in\{1,-1\}$. In particular $a_1=1$. The exact-level
newform data in the modularity argument give this hypothesis.

**Split nonvanishing.** Let $T$ be any finite set of primes containing
the primes dividing $2N$. There is a positive squarefree integer $b>1$
such that

$$
b\equiv1\pmod8,\qquad
\left(\frac b p\right)=1\quad(p\in T,\ p\ne2),
$$

and the finite elliptic $L$-function of $E^{(b)}$ satisfies

$$
\begin{cases}
L_{E^{(b)}}(1)\ne0 & \epsilon=1,\\
L_{E^{(b)}}(1)=0,\quad L'_{E^{(b)}}(1)\ne0 & \epsilon=-1.
\end{cases}
$$

Thus $b$ is the discriminant of a real quadratic field in which every
prime in $T$ splits. The sign is that of $E$. The statement applies to
any entire continuation agreeing with the elliptic series on a right
half-plane, by uniqueness of analytic continuation. Likewise the sign
is determined by the functional equation at level $N$ on $0<\Re s<2$.
Two distinct signs would force the completed function to vanish there,
contrary to $a_1=1$.

We prove the assertion by contradiction for fixed $E,T$. Dirichlet
series run over positive integers. A complex power of a positive
real number uses its real logarithm. Write $e(x)=\exp(2\pi i x)$.

## The local conditions and the completed twists

Choose $M=8N\,(10000!)\prod_{p\in T}p$. Thus every prime $p\nmid M$
exceeds $10000$, which will give an explicit comparison of Euler
factors. Write

$$
W(d)=\#\{v\in(\mathbb Z/M\mathbb Z)^\times\mid v^2=d\bmod M\}
     =\sum_{\substack{\psi\bmod M\\\psi^2=1}}\psi(d).
$$

Indeed on units the sum is the order of the quotient by squares on the
identity coset and zero elsewhere. This order equals the kernel size of
the squaring map. Both expressions vanish on nonunits. Characters
throughout are extended by zero on nonunits, including the principal
character. Thus $W(br^2)=W(b)$ for $(r,M)=1$ and is zero otherwise.
Call $b$ admissible if it is squarefree and $W(b)\ne0$. This includes
$1$. For every admissible $b$, the Kronecker character
$\chi_b(n)=(\frac b n)$ is primitive of conductor $b$, with
$\chi_b(-1)=1$ and $\chi_b(p)=1$ for every $p\mid M$.

Put $\lambda=\sqrt N/(2\pi)$ and $\mathcal A(z)=\lambda^z\Gamma(1+z)$.
For admissible $b$ there is an entire function $G_b$ with

$$
\begin{aligned}
G_b(z)&=b^z\mathcal A(z)L_{E^{(b)}}(1+z) &&(\Re z>-1),\\
G_b(z)&=\epsilon G_b(-z),\\
|G_b(z)|&\ll_E b^{40} &&(|\Re z|\le12).
\end{aligned}
$$

First the elliptic coefficients of $E^{(b)}$ are $a_n\chi_b(n)$.
At every $p\mid M$ the twist is locally trivial since $b$ is a
unit square in $\mathbb Q_p$, using $b\equiv1\bmod8$ at $2$.
At $p\nmid Mb$ both curves have good reduction and the quadratic
character sum counting points is multiplied by $(\frac b p)$.
At $p\mid b$ the curve $E$ has good reduction and $p>10000$. In
a short integral model of unit discriminant the twist multiplies
the two coefficients by $b^2$ and $b^3$. Its discriminant has valuation
$6$, so this model is minimal and the reduced cubic is cuspidal.
The local Euler factor is $1$, as prescribed by $\chi_b(p)=0$.
These identities give the assertion at all prime powers and hence
at all indices.

We construct the corresponding cusp form. The trivial diamond
character means that $f$ is invariant under $\Gamma_0(N)$ for the
weight-two slash action. For $b=1$ use $f$ itself. For $b>1$ write
$T_x=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)$,
$J_L=\left(\begin{smallmatrix}0&-1\\L&0\end{smallmatrix}\right)$.
With the determinant-normalized slash action of weight two the twist is

$$
\begin{aligned}
f_b&=\frac{1}{\tau(\chi_b)}
       \sum_{a\bmod b}\chi_b(a)\, f\vert T_{a/b},
\\
\tau(\chi_b)&=\sum_{a\bmod b}\chi_b(a)e(a/b).
\end{aligned}
$$

The coefficient formula follows from the primitive Gauss sum identity.
The sum is cuspidal at level $Nb^2$. Indeed for a matrix
$\gamma=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$
in $\Gamma_0(Nb^2)$ choose $a'$ with $Aa'\equiv aD\bmod b$.
Then $T_{a/b}\gamma T_{-a'/b}\in\Gamma_0(N)$ and
$\chi_b(a')=\chi_b(a)$ since $D\equiv A^{-1}\bmod b$.
Rational translates preserve vanishing at all rational cusps.
For each unit $a$ choose $c$ with $aNc\equiv-1\bmod b$. The identity

$$
T_{a/b}J_{Nb^2}
=b\begin{pmatrix}(1+aNc)/b&a\\Nc&b\end{pmatrix}J_N T_{c/b}
$$

has middle matrix in $\Gamma_0(N)$. The positive scalar acts trivially.
The permutation $a\mapsto c$ gives the Fricke eigenvalue
$-\epsilon\chi_b(-N)=-\epsilon$. This supplies the scale at which
to complete the twist directly.

Set $L=Nb^2$ and $F_b(v)=f_b(iv/\sqrt L)$. Then
$F_b(v)=\epsilon v^{-2}F_b(1/v)$. The Mellin integral

$$
G_b(z)=\frac{1}{b\lambda}\int_0^\infty v^z F_b(v)\,dv
$$

converges locally uniformly for every $z$ by exponential decay and
reflection. Substitution $v\mapsto1/v$ gives the stated sign. Mellin
integration of the Fourier expansion on a right half-plane gives the
formula with $\mathcal A$. Multiplication of $G_b(s-1)$ by
$(b\lambda)^{1-s}/\Gamma(s)$ gives the entire continuation of the
finite $L$-function and hence the formula for $\Re z>-1$.

For the estimate, recall the local polynomial and coefficient bounds

$$
P_p(X)=1-a_pX+\delta_p X^2,\qquad
\delta_p=\begin{cases}p&p\nmid N,\\0&p\mid N,\end{cases}
\qquad |a_{p^j}|\le(j+1)p^{j/2}.
$$

At a good prime the recurrence with denominator $P_p$ and the Hasse
bound give this inequality by expanding the two geometric series, also
when the roots coincide. At a bad prime $|a_p|\le1$. Multiplicativity
gives $|a_n|\le n^2$ and $|a_n|\ll_\eta n^{1/2+\eta}$ for every
$\eta>0$. Indeed $j+1\le2^j$, and at the finitely many primes with
$p^\eta<2$ the ratios $(j+1)p^{-\eta j}$ are bounded.

Using $\exp(2\pi n u)\ge(nu)^{14}/14!$ gives
$|f_b(iu)|\le14!\,\zeta(12)u^{-14}$. For $|\Re z|\le12$ the integrand
is therefore bounded by a constant times $(\sqrt L)^{14}v^{-2}$ for
$v\ge1$ and by a constant times $(\sqrt L)^{14}$ for $0<v\le1$.
Division by $b\lambda$ gives $O_E(b^{13})$, sufficient for the displayed
bound.

Under the assumed failure of the theorem we now have

$$
G_b(0)=G_b'(0)=0\qquad(b\text{ admissible},\ b>1).
$$

For sign $+1$ the value vanishes by the assumption and the derivative
by evenness. For sign $-1$ oddness forces the value to vanish, and the
derivative of the finite $L$-function vanishes by the assumption.
Differentiating the completing factor adds a multiple of the zero
value. We need no further vanishing statement for $G_1$.

## A correction that enforces reflection

Use the variables and factors

$$
\begin{gathered}
u=1+t,\qquad w=u-z,\qquad
Q_p=p^{-2u},\qquad B_p=\frac{Q_p}{1+Q_p},\\
C(z)=\prod_{p\mid M}P_p(p^{-1-z}),\qquad
\zeta_M(s)=\sum_{(n,M)=1}n^{-s}\quad(\Re s>1).
\end{gathered}
$$

Define multiplicative coefficients $A_n(t)$ by $A_1(t)=1$ and

$$
A_{p^j}(t)=a_{p^j}-B_p a_p a_{p^{j-1}}\qquad(j\ge1).
$$

For $\Re t\ge-1/8$ we have $|B_p|\le2p^{-2-2\Re t}\le2p^{-7/4}$
and $|B_p|\le1$. Every coefficient is holomorphic near each point of
this half-plane. The prime-power bounds give

$$
|A_{p^j}(t)|\le5(j+1)p^{j/2},\qquad
|A_n(t)|\ll_\eta n^{1/2+\eta}.
$$

The second estimate is uniform in $t$. For $j\ge1$ use
$5(j+1)\le10^j$ at primes with $p^\eta\ge10$ and absorb the bounded
ratios for the other primes into a constant.

Start in $10<\Re z\le12$, $\Re t>70$. Define

$$
\begin{aligned}
Z(z,t)&=\sum_d W(d)d^{-w}
 \sum_{(n,M)=1} A_n(t)\left(\frac d n\right)n^{-1-z},\\
H(z,t)&=(t^2-z^2)e^{z^2}\mathcal A(z)C(-z)
             \zeta_M(2u+2z) Z(z,t).
\end{aligned}
$$

The denominator $n$ is odd, so the symbol is Jacobi. Taking
$\eta=1/2$ gives the summable majorant
$O_M(d^{-\Re w}n^{-\Re z})$ even after expansion into the individual
characters of $W$. We can group the terms in either index.

First write $d=br^2$ with $b$ squarefree. Only admissible $b$ and
$(r,M)=1$ contribute. At $p\nmid M$ put
$\alpha=\chi_b(p)$, $X=\alpha p^{-1-z}$, $Y=p^{-2w}$,
$D_p=P_p(X)$ and $U_p=1-B_pa_pX$.
When $p\nmid r$ the local series in $n$ is $U_p/D_p$ by the
coefficient recurrence. When $p\mid r$ the Jacobi symbol kills all
positive powers of $p$ in $n$. Summing the powers of $p$ in $r$
therefore gives

$$
\frac{U_p}{D_p}+\frac{Y}{1-Y}
=\frac{U_p(1-Y)+D_pY}{D_p(1-Y)}.
$$

For $p\mid b$ the numerator is $1$. For $p\nmid Mb$ use
$\alpha^2=1$, $Y=Q_p p^{2z}$ and $(1-B_p)Q_p=B_p$ to obtain

$$
U_p(1-Y)+D_pY
 =1+p^{-3-2t}-B_p\frac{a_p}{p}\chi_b(p)(p^z+p^{-z}).
$$

The last identity explains the choice of $B_p$. The two opposite
powers of $p^z$ have equal coefficients. Denote the product of the
last display over $p\nmid Mb$ by $\mathcal P_b(z,t)$.

One can justify the calculation by starting with the $n$-series for
$r=1$ and multiplying it by $\prod_{p\mid r}D_p/U_p$.
In the initial region $p|X|\le1/16$, $|a_pX|\le1/8$,
$|1-D_p|\le1/4$ and $|U_p|\ge1/2$. The finite product of ratios is
bounded by $r^2$, so the resulting $r$-series with weight $r^{-2w}$
is absolutely convergent and admits the stated Euler product. All
divisions here are local. The primes dividing $M$ are absent from
both sums. Since $\chi_b(p)=1$ at $p\mid M$, the remaining
elliptic Euler product is $\prod_{p\nmid M}D_p^{-1}=C(z)L_{E^{(b)}}(1+z)$.

Using $b^{-w}=b^{-u}b^z$ gives the first expression for the moment,

$$
\begin{aligned}
F(z,t)&=e^{z^2}C(z)C(-z)\zeta_M(2u+2z)\zeta_M(2u-2z),\\
H(z,t)&=(t^2-z^2)F(z,t)
  \sum_{b\ \mathrm{admissible}} W(b)b^{-u}G_b(z)\mathcal P_b(z,t).
\end{aligned}
$$

On the open region $\Re t>-1/8$, $|\Re z|<1/2+2\Re t$, each factor
of $\mathcal P_b$ differs from $1$ by at most $9p^{-3/2}$. Indeed
$|a_p/p|\le2$ and $|p^z+p^{-z}|\le2p^{1/2+2\Re t}$ there. The
products converge locally uniformly, are holomorphic in each variable,
and are bounded independently of $b$ by
$\exp(9\sum_p p^{-3/2})$. They are even in $z$.

For $|\Re z|\le12$ and $\Re t>70$ the summands are $O_{E,M}(b^{-31})$.
Both zeta factors converge absolutely. The expression thus extends
$H$ across this strip, holomorphically in its interior and continuously
on its edges as a function of $z$. It is holomorphic in $t$ and satisfies

$$
H(z,t)=\epsilon H(-z,t).
$$

On $|t-100|<1$ it is bounded uniformly on the entire closed strip.
Indeed $C(\pm z)$ are bounded finite products, the two zeta factors
are uniformly bounded there and
$|e^{z^2}|=\exp((\Re z)^2-(\Im z)^2)$ absorbs the polynomial in $z$.

### What survives at the centre

Normal convergence permits termwise differentiation at $z=0$.
The factors $F$ and $\mathcal P_b$ are even in $z$. Hence, initially
for $|t-100|<1$, the central vanishing assumption gives

$$
\begin{aligned}
H(0,t)&=t^2 V(t)G_1(0),\\
\partial_z H(0,t)&=t^2 V(t)G'_1(0),\\
V(t)&=W(1)F(0,t)\mathcal P_1(0,t).
\end{aligned}
$$

Here $V$ is holomorphic throughout $\Re t>-1/8$. In fact the product
estimate applies for $|\Re z|\le1/16$ throughout this half-plane,
and at $z=0$ both zeta arguments have real part greater than one.
The two right sides are ready to continue to $t=0$. To justify the
same continuation of the left sides, we next work at the right edge
of the strip.

## The character expansion

For a Dirichlet character $\theta$ modulo $q$ define

$$
\mathcal R(\theta,w)=(w-1)L(w,\theta),\qquad
U(\theta,r,w)=\prod_{p\mid r}(1-\theta(p)p^{-w}).
$$

At $w=1$ use the holomorphic extension of $(w-1)L(w,\theta)$.
Both functions are then entire in $w$. At $w=1$ the first is zero unless
$\theta$ is principal, in which case its value is
$\nu(q)=\prod_{p\mid q}(1-1/p)$. The second removes the primes of $r$
from the series, with each prime removed just once. For any integer
$j\ge0$ and $\Re w\ge-j$ it has absolute value at most $r^{j+1}$,
since $1+p^j\le p^{j+1}$.

Now write $n=kr^2$ with $k$ squarefree and $(kr,M)=1$. There is no
coprimality condition between $k$ and $r$. The character
$\kappa_k(d)=(\frac d k)$ is primitive modulo $k$ by the Chinese
remainder theorem and primitivity of each Legendre symbol. We allow
the trivial character of conductor $1$. For each $\psi$ in the
expansion of $W$, let $\theta=\psi\kappa_k$ modulo $Mk$. Then

$$
\psi(d)\left(\frac d {kr^2}\right)
  =\theta(d)\mathbf 1_{(d,r)=1}.
$$

Since $t^2-z^2=(t+z)(w-1)$, summation in $d$ gives a second expression
for the moment in the initial region,

$$
\begin{aligned}
H(z,t)&=(t+z)e^{z^2}\mathcal A(z)C(-z)\zeta_M(2u+2z)
                \sum_{\psi^2=1}\mathcal N_\psi(z,t),\\
\mathcal N_\psi(z,t)&=
\sum_{\substack{k,r\\ k\ \mathrm{squarefree}\\(kr,M)=1}}
        \frac{A_{kr^2}(t)}{(kr^2)^{1+z}}
        \mathcal R(\theta,w)U(\theta,r,w).
\end{aligned}
$$

This cancels the pole at $w=1$. For fixed $10<\Re z\le12$ we first
continue in $t$ where $\Re w>-2$. On the edge $\Re z=12$ we extend to
the full window

$$
\Omega=\{t\in\mathbb C\mid \Re t>-1/8,\ |t|<201\}.
$$

### Estimates for the Dirichlet functions

For primitive $\xi$ of conductor $m$ write $\xi(-1)=(-1)^a$ with
$a\in\{0,1\}$, and set $\rho(\xi)=\tau(\xi)/(i^a\sqrt m)$. This
number has absolute value one. The functional equation with positive
exponent in the Gauss sum gives, for $\Re w<1$,

$$
\begin{aligned}
\mathcal R(\xi,w)
 &=K_a(w)m^{1/2-w}\rho(\xi)L(1-w,\xi^{-1}),\\
K_a(w)
 &=(w-1)\frac{\Gamma_{\mathbb R}(1-w+a)}{\Gamma_{\mathbb R}(w+a)}\\
 &=(w-1)\Gamma_{\mathbb C}(1-w)
 \begin{cases}
 \cos(\pi(1-w)/2)&a=0,\\
 \sin(\pi(1-w)/2)&a=1.
 \end{cases}
\end{aligned}
$$

Here $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and
$\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)$. The last equality
follows by reflection and duplication. The quotient uses the entire
reciprocal gamma function. For $m=1$ the identity at $w=0$ is taken by
continuity. Throughout $-12\le\Re w\le1/2$ we have
$|K_a(w)|\ll e^{3|w|}$, by $|\Gamma(1-w)|\le\Gamma(1-\Re w)$
and the exponential bounds for sine and cosine.

We shall use the uniform estimate

$$
|\mathcal R(\theta,w)|\ll q^4 e^{5|w|}
             \qquad(\Re w\ge-2).
$$

For a primitive nonprincipal character of modulus $m$, partial sums
are bounded by $m$. Partial summation gives
$|L(s,\xi)|\le m |s|/\Re s$ for $\Re s>0$. For conductor one use

$$
(s-1)\zeta(s)=s+(s-1)s\int_1^\infty
  (\lfloor x\rfloor-x)x^{-s-1}\,dx \qquad(\Re s>0),
$$

which is $O((1+|s|)^2)$ on $\Re s\ge1/2$. These estimates give the
claim for primitive characters on $\Re w\ge1/2$. For
$-2\le\Re w\le1/2$ apply the functional equation. The conductor
factor is at most $m^3$ and the reflected series is
$O(m e^{2|w|})$ by the same estimates, with $|w|\ge1$ required
for this last bound in the zeta case. The remaining closed unit disk
for the regularized zeta function is compact. Finally inducing from
$m$ to $q$ inserts factors $1-\xi(p)p^{-w}$ for $p\mid q$, $p\nmid m$.
Their product is bounded by $(q/m)^3$, which proves the estimate.

For $10<\Re z\le12$ and $t\in\Omega$ with $\Re w>-2$, this bound
applies with $q=Mk$. The factors $U$ are bounded by $r^3$ and
$|A_{kr^2}(t)|\ll kr^2$. Each summand of $\mathcal N_\psi$ is
therefore bounded by

$$
O_{E,M}\big(e^{5|z|}r^{-17}k^{-6}\big).
$$

This gives normal convergence and holomorphy in $t$ on that part
of the window. We need a second continuation for $\Re z=12$ and
$\Re w<-3/2$. There the functional equation in $w$ will leave a
series in $k$ with exponent $3/2+t$. We first obtain its continuation
with a bound uniform in the period of its coefficients.

## A uniform estimate for periodic coefficients

Write $s=3/2+t$. Let $R\ge1$ be an integer and $h$ a function of
period $R$ on the integers with $|h|\le1$. Initially for $\Re t>2$
consider $\sum_n a_n h(n)n^{-s}$. Its continuation to $\Re t>-1/4$
is holomorphic and bounded by $O_E(R)$ on
$\Re t\ge-1/8$, $|t|\le405$.

Indeed, let $\widehat h(j)=R^{-1}\sum_{m\bmod R} h(m)e(-jm/R)$, so
$|\widehat h(j)|\le1$. By Fourier inversion

$$
\Phi(y)=\sum_{j\bmod R}\widehat h(j) f(j/R+iy)
       =\sum_n a_n h(n)e^{-2\pi ny}.
$$

The Petersson bound
$y|f(x+iy)|\ll_E1$ follows from invariance, finite index and vanishing
at all cusps. For $y\ge1$ the Fourier series gives uniform decay
$O_E(e^{-2\pi y})$. Thus $|\Phi(y)|\ll_E R e^{-y}/y$ for all $y>0$.
The normalized Mellin integral

$$
\frac{(2\pi)^s}{\Gamma(s)}
   \int_0^\infty y^{s-1}\Phi(y)\,dy
$$

agrees with the series by absolute convergence for $\Re t>2$. The
integral converges locally uniformly on $\Re s>1$ and has absolute
value $O_E(R\Gamma(\Re s-1))$ before normalization. The claimed bound
follows by compactness.

### Restriction to squarefree indices

We now replace $a_n$ by $\mathbf 1_{n\ \mathrm{squarefree}}A_n(t)$.
This is the Dirichlet convolution of $a$ with the multiplicative
sequence $c_d(t)$ given by

$$
\begin{aligned}
\sum_{j\ge0}c_{p^j}(t)X^j
 &=(1+A_p(t)X)P_p(X)\\
 &=1-B_p a_p X+(\delta_p-A_p(t)a_p)X^2+A_p(t)\delta_p X^3.
\end{aligned}
$$

The three nonconstant coefficients are bounded respectively by $21$,
$21p$ and $21p^{3/2}$ for $\Re t\ge-1/8$, including the primes of
bad reduction. Hence

$$
\sum_d d^{-11/8}\sup_{\Re t\ge-1/8}|c_d(t)|<\infty.
$$

In fact the sum is bounded by the product over primes with local
factors $1+21(p^{-11/8}+p^{-7/4}+p^{-21/8})$. Grouping the first
variable of the convolution by its residue class gives

$$
\sum_{j\bmod R}
\left(\sum_{d\equiv j\bmod R} c_d(t)d^{-s}\right)
\left(\sum_n a_n h(jn)n^{-s}\right).
$$

The first series converge normally for $\Re t>-1/8$ and the sum
over $j$ of their absolute values is uniformly bounded. Use the
Mellin continuations in the second parentheses. This proves holomorphic
continuation to $\Re t>-1/8$ with the same $O_E(R)$ estimate in
the window. The convolution and regrouping are absolutely convergent
where $\Re t>2$.

Allow now $h_t(k)$ to be holomorphic in $t$ on an arbitrary open
subset of $\Omega$ for each $k$, with period $R$ in $k$ and
$|h_t(k)|\le D$ for some $D>0$. Use the finite linear combination
of the continuations for residue class indicators, with coefficients
$h_t(j)$. Its bound is $O_E(RD)$. To see why no extra factor $R$
occurs, fix $t_0$ in the open set and freeze all $h_{t_0}(j)$.
The combination with these constant coefficients agrees with the
continuation for the single function $h_{t_0}$ on the whole connected
half-plane $\Re t>-1/8$, by equality for $\Re t>2$. Evaluate at $t_0$
and apply the preceding estimate to $h_{t_0}/D$. This argument works
even on components disjoint from the original region of convergence.

### The square factor

If $r\mid R$, the same construction yields a holomorphic function
$\mathcal S_{r,h}$ on the chosen open set satisfying

$$
\begin{aligned}
\mathcal S_{r,h}(t)
  &=\sum_{k\ \mathrm{squarefree}} A_{kr^2}(t)h_t(k)k^{-s}
       &&(\Re t>2),\\
|\mathcal S_{r,h}(t)|&\ll_E R D r^3.
\end{aligned}
$$

For squarefree $k$ put $g=(k,r)$ and $l=k/g$. Then $g$ is a
squarefree divisor of $r$ and $l$ is squarefree with $(l,r)=1$.
Conversely these data give exactly the required $k$. Since
$A_{kr^2}=A_{gr^2}A_l$, sum over $g$ the preceding squarefree
continuations for $h_t(gl)\mathbf 1_{(l,r)=1}$ multiplied by
$A_{gr^2}(t)g^{-s}$. The period remains $R$. The multiplier is
$O_E(gr^2g^{-11/8})=O_E(r^2)$ and there are at most $r$ terms.
This gives the bound, with the claimed expansion by absolute
convergence.

## Reflection on the right edge

Fix $\Re z=12$ and take $t\in\Omega$ with $\Re w<-3/2$. Let
$\psi^*$ be the primitive character of conductor $m\mid M$ inducing
$\psi$. For squarefree $k$ with $(kr,M)=1$, the character
$\xi=\psi^*\kappa_k$ is primitive of conductor $mk$, since $(m,k)=1$.
Removing the primes lost in induction gives exactly

$$
\mathcal R(\theta,w)U(\theta,r,w)
 =\mathcal R(\xi,w)U(\xi,Mr,w).
$$

This follows first from Euler products and then by continuation.
Primes dividing $mk$ already have $\xi(p)=0$. Apply the functional
equation to $\xi$ and expand the absolutely convergent series
$L(1-w,\xi^{-1})=\sum_\ell \xi^{-1}(\ell)\ell^{w-1}$. In the
$k$-variable the conductor power gives the cancellation

$$
k^{-1-z}k^{1/2-w}=k^{-3/2-t}.
$$

The remaining factor for fixed $r,\ell$ and squarefree $k$ is

$$
h_t(k)=K_{a(\xi)}(w)\rho(\xi)\xi^{-1}(\ell)U(\xi,Mr,w)
          \qquad ((kr,M)=1),
$$

and is set to zero when $(kr,M)>1$. Here $a(\xi)$ denotes the parity
in the functional equation. We need to extend these values periodically
in $k$ without losing holomorphy in $t$.

### The phase of the quadratic Gauss sum

For odd squarefree $k$ the precise identity is

$$
\tau(\kappa_k)=\sum_{x\bmod k}e(x^2/k)
  =\frac{(1+i)(1+(-i)^k)}{2}\sqrt k
  =i^{a(\kappa_k)}\sqrt k.
$$

For the first equality count the roots of $x^2=y$ at each prime
dividing $k$. Their number modulo $k$ is
$\prod_{p\mid k}(1+(\frac y p))$. After expansion, every term indexed
by a proper divisor of $k$ sums to zero against $e(y/k)$ by grouping
the lifts of each residue. This includes all cases, with the empty
product understood for $k=1$.

To fix the square root in the second equality, put
$\vartheta(\tau)=\sum_{n\in\mathbb Z}\exp(\pi i n^2\tau)$ and let
$\tau=-1/(iY-k/2)=2/k+\Delta$ with $Y\downarrow0$. Then
$\Delta\sim4iY/k^2$. Grouping by $n\bmod k$ and applying Gaussian
Poisson summation gives

$$
\lim_{Y\downarrow0}\sqrt Y\,\vartheta(\tau)
   =\frac12\sum_{x\bmod k}e(x^2/k).
$$

Indeed the sum of $\exp(\pi i n^2\Delta)$ in each residue class has
zero frequency $1/\sqrt{-i k^2\Delta}\sim1/(2\sqrt Y)$.
The relative contribution of nonzero frequencies is bounded by
$\sum_{j\ne0}\exp(-\pi j^2/(4Y))$, since
$\Im(-1/(k^2\Delta))=1/(4Y)$. On the other hand Poisson summation
gives $\vartheta(\tau)=(-i\tau)^{-1/2}\vartheta(iY-k/2)$ with the
principal square root. The first factor tends to $(1+i)\sqrt k/2$.
In the second the even and odd Gaussian sums, scaled by $\sqrt Y$,
each tend to $1/2$ before insertion of the phases $1$ and $(-i)^k$.
Equating the two limits yields the asserted phase.

In the Gauss sum of $\xi$ use the representatives $kx+my$ with
$x\bmod m$ and $y\bmod k$. The additive character separates, and the
multiplicative character supplies the two factors $\psi^*(k)$ and
$\kappa_k(m)$. Division by the parity and conductor factors now gives

$$
\rho(\xi)=\rho(\psi^*)\psi^*(k)\left(\frac m k\right)
  \begin{cases}
  1& k\equiv1\pmod4,\\
  \psi^*(-1)& k\equiv3\pmod4.
  \end{cases}
$$

The last factor accounts for the minus sign when both characters
are odd.

### Period and convergence of the reflected series

For fixed positive $d$, the value $(\frac d k)$ on odd $k$ depends
only on $k\bmod 4d$ by quadratic reciprocity and its supplement at
$2$, including the value zero. Apply this to $d=m,\ell$ and to each
prime dividing $Mr$. The class of $k$ modulo $R=8Mr\ell$ thus
determines the coprimality test, parity, root number, dual character
value and every Euler factor of $h_t(k)$ for squarefree $k$. For
each class meeting this support choose one such representative and
use its analytic function throughout the class. Use zero on all other
classes. This supplies the required periodic extension.

We have $-12\le\Re w<-3/2$ and $|w|\le202+|z|$. Thus $h_t$ is
holomorphic in $t$ on this part of the window and satisfies
$|h_t(k)|\le C_0e^{C_0|z|}r^{13}$ for a constant depending only
on $M$, by the bound for $K_a$ and $|U(\xi,Mr,w)|\le(Mr)^{13}$.
Use the periodic series just constructed to define

$$
\mathcal N_\psi^{\mathrm{ref}}(z,t)
  =m^{1/2-w}\sum_{r,\ell}r^{-2-2z}\ell^{w-1}\mathcal S_{r,h}(t),
$$

where $h$ depends on $\psi,z,r,\ell$. Since
$\Re w=\Re t-11>-11-1/8$, the conductor factor is at most
$M^{12}$ in absolute value. The absolute bound for each term,
including this factor, is a constant depending on $E,M$ times

$$
e^{C_0|z|} r^{-26}\ell^{-5/2}\,(r\ell)\,r^{13}r^3
     =e^{C_0|z|} r^{-9}\ell^{-3/2}.
$$

This proves normal convergence. In the overlap
$-2<\Re w<-3/2$ one has $9<\Re t<19/2$. Hence $\mathcal S_{r,h}$
is given by its series. For fixed $r$ the interchange of $k$ and
$\ell$ is absolute, since $|A_{kr^2}(t)|\ll_E kr^2$ and the bound
for $h_t(k)$ is independent of $\ell$. The functional equation
calculation therefore identifies the two expressions for each $r$,
and summing gives equality on the overlap.

The two expressions together continue $\mathcal N_\psi$ to all
of $\Omega$ on the right edge. Their growth in $|z|$ is at most
exponential, uniformly in $t$. In the prefactor of $H$, the gamma
function is bounded by $\Gamma(13)$, the finite product is bounded
and the zeta series converges uniformly. The Gaussian $e^{z^2}$
absorbs the linear factor and the exponential growth. We have thus
continued $H(z,\cdot)$ to $\Omega$ with a bound independent of $z$
on $\Re z=12$. Reflection by $\epsilon$ gives the same conclusion
on $\Re z=-12$.

## Continuing the Taylor expansion through the strip

Take $R_0=100+1/16$ and $\mathcal D=\{t\mid |t-100|<R_0\}$. The
closed disk lies inside $\Omega$, since its leftmost point is
$-1/16$ and $|t|\le200+1/16$. In particular $0$ is interior.
For $|\Re z|\le12$ form the Taylor coefficients of the initial germ

$$
b_j(z)=\frac{1}{j!}\partial_t^j H(z,100)\qquad(j\ge0).
$$

For each $j$ these are holomorphic in the open strip, continuous on
its closure and bounded there by $B2^j$ using Cauchy's estimate on
the circle of radius $1/2$ and the initial uniform bound $B$.

For clarity, the regularity in $z$ follows already from the separate
regularity proved above. For a family bounded by $B$ on a closed
$t$-disk of radius $a$, its first divided difference about the centre,
filled in at that point by the derivative, is bounded by $2B/a$ by
the maximum principle. Repeating gives a bound $4B/a^2$ for the
second divided difference. Thus the difference quotients approach
the derivative uniformly in $z$, including on the edges. Apply this
argument successively to the derivatives, which have uniform Cauchy
bounds on smaller disks. This proves the assertion without any
uniformity assumption on the continuity of the boundary values.

On each edge the continuation agrees with the initial germ near
$100$. Cauchy's estimate on the circle of radius $R_0$ now gives
$|b_j(z)|\le B_1 R_0^{-j}$, with $B_1$ independent of $z$ and $j$.
The same estimate holds throughout the strip by the bounded strip
maximum principle. Indeed for fixed $j$ multiply by
$\exp(\delta z^2)$ with $\delta>0$ and use the maximum principle
on rectangles of increasing height. Boundedness by $B2^j$ makes the
horizontal contributions tend to zero. The vertical contributions
are at most $e^{144\delta}B_1 R_0^{-j}$. Let $\delta$ decrease to
zero.

Consequently the series

$$
\widetilde H(z,t)=\sum_{j\ge0} b_j(z)(t-100)^j
$$

converges uniformly on the closed strip for $t$ in compact subsets
of $\mathcal D$. It equals $H$ for $|t-100|<1$. In the open strip
it is holomorphic in both variables by normal convergence. In
particular $\partial_z\widetilde H(0,t)$ is holomorphic in $t$ on
$\mathcal D$, also seen from $|b'_j(0)|\le B_1 R_0^{-j}/12$ by
Cauchy's estimate on circles of radius tending to $12$.

The identity theorem therefore gives throughout $\mathcal D$

$$
\begin{aligned}
\widetilde H(0,t)&=t^2 V(t)G_1(0),\\
\partial_z\widetilde H(0,t)&=t^2 V(t)G'_1(0).
\end{aligned}
$$

At $(0,0)$ the value and both first partial derivatives vanish.
The diagonal function $d(t)=\widetilde H(t,t)$ is holomorphic on
$\mathcal D\cap\{|\Re t|<12\}$ and satisfies $d(t)=O(|t|^2)$ at
the origin.

## The pole on the diagonal

For fixed $10<\Re z\le12$ the regularized character expression and
$\widetilde H(z,t)$ agree near $t=100$. They are holomorphic in $t$
on the convex intersection

$$
\mathcal D\cap\{t\mid \Re t>\Re z-3\},
$$

since the second condition is exactly $\Re w>-2$ and the remaining
zeta factor converges absolutely. They agree there by uniqueness.
Take $z=t$ for $t\in\mathcal D$ with $10<\Re t<12$. This sets $w=1$.
Only a principal character $\psi\kappa_k$ can contribute. By
coprimality of $M,k$ both characters must be principal, so primitivity
of $\kappa_k$ forces $k=1$. For this term $\mathcal R$ has value
$\nu(M)$ and $U$ restores the additional factors at the primes
dividing $r$. Thus

$$
\begin{aligned}
d(t)&=t S(t) D_M(t),\\
S(t)&=2e^{t^2}\mathcal A(t)C(-t)\zeta_M(2+4t),\\
D_M(t)&=\sum_{(r,M)=1} A_{r^2}(t)r^{-2-2t}\nu(Mr).
\end{aligned}
$$

The last series is holomorphic for $\Re t>0$. On $\Re t\ge\delta>0$
use $\eta=\delta/2$ in the coefficient estimate to obtain a majorant
$O_\delta(r^{-1-\delta})$. Hence the identity for $d$ continues
throughout the connected region $\mathcal D\cap\{0<\Re t<12\}$.
Moreover $S$ is holomorphic near $0$ and $S(0)\ne0$. At each
$p\mid M$ the factor of $C(0)$ is $(p+1-a_p)/p$ at good reduction
and $(p-a_p)/p$ at bad reduction, both strictly positive. Also
$\mathcal A(0)=1$ and $\zeta_M(2)>0$. Since $d(t)=O(|t|^2)$, we
obtain the real estimate

$$
|D_M(t)|=O(t)\qquad(t\downarrow0).
$$

## Comparison with the Rankin series

For real $t>0$ compare the three absolutely convergent series

$$
\begin{aligned}
\mathcal B(t)&=\sum_n |a_n|^2 n^{-2-2t},\\
\zeta(1+2t)&=\sum_n n^{-1-2t},\\
\frac{D_M(t)}{\nu(M)}
  &=\sum_{(r,M)=1} A_{r^2}(t)r^{-2-2t}\nu(r).
\end{aligned}
$$

For the first, use $|a_n|\ll_\eta n^{1/2+\eta}$ with $\eta<t$.
The coefficients of all three series are multiplicative. Denote
their local factors at $p$ by $\mathcal B_p$, $\mathcal Z_p$ and
$\mathcal D_p$, respectively. We show that the loss in comparing
$\mathcal B_p$ with $\mathcal Z_p|\mathcal D_p|$ has a convergent
product uniform in $t$.

Suppose $p\nmid M$. Then $p>10000$ and $p$ is good. Write

$$
x=1/p,\qquad c=|a_p|^2p^{-2-2t}\le4x,\qquad
y=p^{-1-2t}\le x.
$$

Since $a_{p^2}=a_p^2-p$ and $0\le B_p\le x$, the first nonconstant
term of $\mathcal D_p$ is

$$
(1-x)(c-y-B_pc)\ \ge\ c-y-8x^2.
$$

Indeed the two losses from $c$ are at most $xc+B_pc$. For the terms
of index $j\ge2$ in the two local series $\mathcal B_p$ and
$\mathcal D_p$ the respective absolute bounds are $(j+1)^2 x^j$
and $5(2j+1)x^j$. Both tails are bounded by
$\sum_{j\ge2}5(4x)^j\le160x^2$. Consequently

$$
\begin{aligned}
\mathcal B_p&\le1+c+160x^2,\\
|\mathcal D_p|&\ge1+c-y-168x^2\ge1-2x\ge1/2,\\
\mathcal Z_p&\ge1+y.
\end{aligned}
$$

In particular $y|\mathcal D_p|\ge y-2x^2$. Adding this to the
second lower bound and using $1024x^2|\mathcal D_p|\ge512x^2$
gives

$$
\mathcal B_p\le(1+1024x^2)\mathcal Z_p|\mathcal D_p|.
$$

For $p\mid M$ we have $\mathcal D_p=1$, $\mathcal Z_p\ge1$ and
$\mathcal B_p\le\sum_{j\ge0}(j+1)^2 2^{-j}$. There are only finitely
many such primes. Taking limits of finite products and using
$\prod_p(1+1024/p^2)<\infty$ gives

$$
\mathcal B(t)\ll_M\zeta(1+2t)|D_M(t)|.
$$

Since $\zeta(1+2t)\le1+1/(2t)$, the real estimate from the diagonal
would make $\mathcal B(t)$ bounded as $t\downarrow0$. Every finite
partial sum has the same bound by positivity. Taking the limit in
each finite sum separately would therefore give

$$
\sum_n \frac{|a_n|^2}{n^2}<\infty.
$$

## Divergence of the second moment

We finish by proving directly that this series diverges. For $y>0$
Fourier orthogonality on an integral number of periods gives

$$
\int_0^{65} \big(y|f(x+iy)|\big)^2\,dx
    =65\sum_n y^2|a_n|^2 e^{-4\pi ny}.
$$

The expansion is absolutely convergent for each $y>0$. Since
$ny\le e^{2\pi ny}$, the summands on the right are dominated by
$|a_n|^2/n^2$. If the latter series converged, the integral would
tend to zero as $y\downarrow0$ by dominated convergence.

The invariant function $(\Im z\,|f(z)|)^2$ gives a positive lower
bound for the same integrals along a sequence of heights. Choose
$H_0\ge2$ so large that $f$ has no zero for $\Im z\ge H_0/2$.
This is possible since $f=q+O(q^2)$ at infinity. By periodicity
and compactness there is $b_0>0$ with

$$
(\Im z\,|f(z)|)^2\ge b_0
          \qquad(H_0/2\le\Im z\le64H_0).
$$

For an integer $J\ge1$ set $y=1/(H_0(NJ)^2)$. Consider pairs of
integers $m,j$ with

$$
J/8<m\le J,\qquad 0\le j<8J,\qquad (m,1+Nj)=1.
$$

There are at least $7J^2$ pairs before imposing coprimality. For
$2\le d\le J$, at most $(J/d)(8J/d+1)\le9J^2/d^2$ of them have
$d\mid m$ and $d\mid1+Nj$. Indeed the latter congruence is impossible
unless $(N,d)=1$, and then specifies one residue class of $j$.
Using

$$
\frac{1}{d^2}\le\frac{2}{2d-1}-\frac{2}{2d+1}
$$

bounds the number discarded by $6J^2$, leaving at least $J^2$ pairs.

To each attach the reduced fraction $a/c=(1+Nj)/(Nm)$. It satisfies
$NJ/8<c\le NJ$ and $0<a/c\le64$. The fractions are distinct and the
distance between any two is at least $1/(NJ)^2$. The intervals
$(a/c,a/c+y]$ are therefore disjoint and contained in $(0,65]$.
By Bézout's identity $(-c,a)$ is the bottom row of a determinant-one
integer matrix $\gamma$. It belongs to $\Gamma_1(N)$ since $N\mid c$,
$a\equiv1\bmod N$ and the determinant forces the other diagonal entry
to be $1\bmod N$. For $x$ in the corresponding interval,
$0<cx-a\le cy$, so

$$
\frac{H_0}{2}\le
\Im\big(\gamma(x+iy)\big)
 =\frac{y}{(cx-a)^2+(cy)^2}
 \le64H_0.
$$

Weight-two invariance transports the lower bound $b_0$ to the
integrand on each interval. Hence

$$
\int_0^{65} \big(y|f(x+iy)|\big)^2\,dx
   \ge b_0 J^2 y=\frac{b_0}{H_0N^2}>0
$$

as $J$ tends to infinity. This contradicts the limit forced by the
diagonal. Thus some admissible $b>1$ has $G_b(0)\ne0$ or
$G_b'(0)\ne0$. For sign $+1$ evenness leaves only the value. For
sign $-1$ oddness leaves only the derivative. The completing factor
is nonzero at the centre, giving respectively a nonzero central value
or a simple central zero of the finite $L$-function. The choice
of $M$ supplies every prescribed splitting condition.
