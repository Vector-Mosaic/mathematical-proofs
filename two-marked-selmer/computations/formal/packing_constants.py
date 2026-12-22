"""Rational certificates for the cubic class bound and spherical-cap exponent.
Run with ordinary Python 3.10+ from any directory. No external dependencies.
The analytic inequalities as inputs are described in §9 of the accompanying manuscript.
"""
from fractions import Fraction as Q
from math import isqrt


def enclose_log(x):
    """Return rational lower and upper bounds using the odd powers of z."""
    if x <= 0:
        raise ValueError("log needs positive input")
    # The only inputs in this file lie in [1/40, 2].
    # Rescale by powers of two so that |z| <= 1/3.
    if x < 1:
        lo, hi = enclose_log(2 * x)
        l2, u2 = enclose_log(Q(2))
        return lo - u2, hi - l2
    if x > 2:
        raise ValueError("input outside the certificate")
    z = (x - 1) / (x + 1)
    n = 24
    lower = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(n))
    return lower, lower + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))


def entropy(v):
    """(1+v) log(1+v) - v log v is increasing for v > 0."""
    a, b = enclose_log(v+1)
    c, d = enclose_log(v)
    return (1+v)*a-v*d, (1+v)*b-v*c


def sphere_exponent(c):
    """Natural logarithm KL bound per dimension for angular cosine c."""
    q = 1 - c*c
    scale = 10**18
    t = isqrt((q.numerator*scale*scale)//q.denominator)
    l, u = Q(t, scale), Q(t+1, scale)
    if not (0 < l and l*l <= q < u*u and u < 1):
        raise ArithmeticError("invalid enclosure of the sine")
    return entropy((1/u-1)/2)[0], entropy((1/l-1)/2)[1]


def certify(label, bounds, lower, upper):
    if not Q(lower) < bounds[0] <= bounds[1] < Q(upper):
        raise ArithmeticError(f"failed certificate for {label}")
    print(f"{lower} < {label} < {upper}")


def main():
    l2, u2 = enclose_log(Q(2))
    r, s = sphere_exponent(Q(1, 2))
    a, b = sphere_exponent(Q(1, 3))
    certify("B(1/2)", (r, s), "0.27823866", "0.27823868")
    certify("B(1/3)", (a, b), "0.13680776", "0.13680778")
    if not 0 < r < s < l2:
        raise ArithmeticError("cubic bound denominator")
    cubic = 1/(6*(1-r/u2)), 1/(6*(1-s/l2))
    certify("cubic exponent", cubic, "0.2784337", "0.2784338")
    c = Q("0.2785")
    certify("partner exponent", (a*c/u2, b*c/l2), "0.05496807", "0.05496808")
    # A fixed 0.0001 of total slack in the spherical exponent is allowed.
    allowance = Q("0.0001")
    certify("partner exponent with slack",
            ((a+allowance)*c/u2, (b+allowance)*c/l2), "0.05500", "0.0551")


if __name__ == "__main__":
    main()
