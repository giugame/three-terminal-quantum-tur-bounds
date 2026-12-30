"""Exact certificates for the entropy bound and its failure outside the model.

Run with Python 3.10 or later, using python -I -S verify.py. This file needs
only the standard library. It writes verification_report.json beside itself.

The two independent path calculations use different logarithm enclosures.
The two polynomial calculations use sparse expansion and Newton interpolation.
See certificate_notes.md for degree bounds and proof_summary.md for limits.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import groupby, product
from math import factorial, isqrt, lcm, prod
from pathlib import Path
from random import Random
import json

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parent
# SHA-256 of the source paper, arXiv:2612.04346v1. No PDF input is required.
SOURCE = "75bdfd1c59e8025b17cbcf60edd1d9e6fa79b710746fd7849529b3415fbee188"


# Sparse certificate for the original kernel

# Sparse polynomials in Z[A,B,C,w]. Exponents are ordinary 4-tuples.
ZERO_EXP = (0, 0, 0, 0)
ONE = {ZERO_EXP: 1}
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def add(*polys):
    out = {}
    for poly in polys:
        for exp, n in poly.items():
            out[exp] = out.get(exp, 0) + n
    return {e: n for e, n in out.items() if n}


def sub(p, q):
    return add(p, {e: -n for e, n in q.items()})


def mul(*polys):
    out = ONE
    for poly in polys:
        result = {}
        for (a, b, c, w), x in out.items():
            for (i, j, k, t), y in poly.items():
                exp = (a + i, b + j, c + k, w + t)
                result[exp] = result.get(exp, 0) + x * y
        out = {e: n for e, n in result.items() if n}
    return out


def sq(p):
    return mul(p, p)


def kernel_polynomial():
    A, B, C, w = ({tuple(int(j == i) for j in range(4)): 1} for i in range(4))
    q = [add(ONE, A), add(ONE, A, B), add(ONE, A, B, C)]
    # A>0, B,C>=0 and B+C>0. Each F_k is strictly positive.
    D = mul(*(add(qk, ONE) for qk in q))
    u = [sub(q[i], q[j]) for k, i, j in CYCLIC]
    v = [mul(add(q[i], q[j]), add(q[k], ONE)) for k, i, j in CYCLIC]
    d = [mul(u[k], add(q[k], ONE)) for k in range(3)]
    F = [add(sq(add(q[i], q[j])), mul({ZERO_EXP: 4}, w, q[i], q[j]))
         for k, i, j in CYCLIC]
    N = add(*(mul(v[k], sq(sub(d[i], d[j]))) for k, i, j in CYCLIC))
    H = mul(D, add(*(mul(v[i], v[j]) for k, i, j in CYCLIC)))
    assert not add(*d)
    assert min(N.values()) > 0
    assert N[(0, 2, 0, 0)] > 0 and N[(0, 0, 2, 0)] > 0
    gap = sub(H, N)
    assert min(gap.values()) > 0 and gap[ZERO_EXP] > 0
    terms = add(*(mul(sq(u[k]), v[k], F[i], F[j]) for k, i, j in CYCLIC))
    return sub(mul(add(H, mul(w, gap)), terms), mul(D, N, *F))


def verify_sparse():
    P = kernel_polynomial()
    assert len(P) == 1814
    assert all(min(e) >= 0 and e[3] <= 3 for e in P)
    difficult = 0
    blocks = 0
    for abc, group in groupby(sorted(P), key=lambda exp: exp[:3]):
        coeff = [0, 0, 0, 0]
        for exp in group:
            coeff[exp[3]] = P[exp]
        c0, c1, c2, c3 = coeff
        blocks += 1
        assert min(c0, c2, c3) >= 0, (abc, coeff)
        if c1 < 0:
            # AM-GM on c0/2, c0/2, c3*w^3 proves c0+c3*w^3 >= -c1*w.
            assert 27 * c3 * c0**2 >= 4 * (-c1)**3, (abc, coeff)
            difficult += 1
    assert difficult == 30
    # Strictness for every w>0 follows from at least one of these positive
    # terms. Both belong to groups with all coefficients nonnegative.
    assert P[(2, 4, 0, 1)] == P[(2, 0, 4, 1)] == 3072
    print(f"PASS. {len(P)} nonzero terms, {blocks} cubic blocks, "
          f"{difficult} AM-GM checks. 0 < Q < 1 and P > 0 on the open domain.")
    return P


# Bernoulli moments and rational witnesses

H = F(1, 2)
ZERO = F(0)


def check(condition, why):
    if not condition:
        raise ArithmeticError(why)


def atanh_bounds(z, n=14):
    """The omitted sum is at most z^(2n+1)/((2n+1)(1-z^2))."""
    check(0 <= z < 1, "atanh argument")
    lo = sum(z**k / k for k in range(1, 2*n, 2))
    return lo, lo + z**(2*n+1) / ((2*n+1)*(1-z*z))


@lru_cache(maxsize=512)
def log_bounds(q):
    """ln q = k ln 2 + 2 atanh((r-1)/(r+1)), 1 <= r < 2."""
    q = F(q)
    check(q >= 1, "range reduction")
    k = q.numerator.bit_length() - q.denominator.bit_length()
    if q < (1 << k):
        k -= 1
    r = q / (1 << k)
    check(1 <= r < 2, "mantissa")
    a = atanh_bounds(F(1, 3))
    b = atanh_bounds((r-1)/(r+1))
    return tuple(2*(k*u+v) for u, v in zip(a, b))


def entropy_bounds(q, coeff):
    lo = hi = ZERO
    for x, c in zip(q, coeff, strict=True):
        a, b = log_bounds(x)
        lo += c*(a if c >= 0 else b)
        hi += c*(b if c >= 0 else a)
    return lo, hi


def scaled_atanh(t):
    a, b = log_bounds((1+t)/(1-t))
    return t*a/2, t*b/2


def certify_above_floor(c, slo):
    """Require C strictly below the floor threshold, using an upper dyadic root."""
    check(0 < c < 1, "moment ratio out of range")
    d = 1 << 90
    t = F(isqrt((c.numerator*d*d)//c.denominator) + 1, d)
    check(c < t*t and t < 1 and scaled_atanh(t)[1] < slo, "uncertified separation")


def raw(f, eps, theta, enumerate_paths=True):
    """Return m, E2 and coefficients of x in S via two independent computations."""
    n = len(f)
    avg = sec = ZERO
    coeff = [ZERO]*n
    for step, p in ((1, theta), (-1, 1-theta)):
        d = [eps[(i+step) % n]-eps[i] for i in range(n)]
        check(sum(d) == 0, "gap telescoping")
        mean = sum(a*b for a, b in zip(d, f))
        second = mean*mean + sum(a*a*b*(1-b) for a, b in zip(d, f))
        a = [f[(i-step) % n]-f[i] for i in range(n)]
        if enumerate_paths:
            mass = w1 = w2 = ZERO
            entropy = [ZERO]*n
            for u in product((0, 1), repeat=n):
                weight = prod(y if z else 1-y for z, y in zip(u, f))
                change = [u[(i-step) % n]-u[i] for i in range(n)]
                work = sum(b*c for b, c in zip(eps, change))
                heat = [-b*c for b, c in zip(eps, change)]
                check(sum(change) == 0 and work == -sum(heat), "path first law")
                mass += weight
                w1 += weight * work
                w2 += weight * work**2
                for i in range(n):
                    entropy[i] += weight * change[i]
            check((mass, w1, w2, entropy) == (1, mean, second, a), "TPM vs independent")
        avg += p*mean
        sec += p*second
        for i in range(n):
            coeff[i] += p*a[i]
    return avg, sec, coeff


def channel_data(f, eps):
    """Eq. (11), (12) and (B15), retaining equal-x pairs. Cyclic orientation."""
    m = e2 = pi = absolute = ZERO
    a = [ZERO]*3
    for i, j in ((0, 1), (1, 2), (2, 0)):
        u, v = f[i], f[j]
        gap, delta = eps[i]-eps[j], v-u
        b = u+v-2*u*v
        check(b == delta**2 + u*(1-u)+v*(1-v), "B15")
        if b:
            pi += delta*delta/b
        m += H*delta*gap
        absolute += H*abs(delta*gap)
        e2 += H*b*gap*gap
        a[i] += H*delta
        a[j] -= H*delta
    return (m, e2, a), pi, absolute


def physical(q, eps, theta):
    q = tuple(map(F, q))
    check(all(x > 1 for x in q) and all(x > 0 for x in eps), "domain")
    lo_hi = [log_bounds(x) for x in q]
    for i in range(1, len(q)):
        check(lo_hi[i-1][1]*eps[i] < lo_hi[i][0]*eps[i-1], "temperature order")
    f = [1/(1+x) for x in q]
    m, e2, a = raw(f, eps, theta)
    lo, hi = entropy_bounds(q, a)
    v = e2 - m*m
    check(v > 0 and m != 0 and 0 < lo <= hi, "physical witness")
    c = 2*m*m/e2
    rec = dict(q=list(map(str, q)), epsilon=list(map(str, eps)), theta=str(theta),
               mean=str(m), second=str(e2), variance=str(v), R=str(v/(m*m)), C=str(c),
               S_bounds=[str(lo), str(hi)], S_coefficients=list(map(str, a)))
    return rec, c, lo, hi


def interpolation():
    """Tensor grids check identities of bounded degree in each input.

    Moments and entropy coefficients have degree at most two in each
    occupation and gap. Each occupation appears at most linearly in a path
    weight. For the boundary identities theta also enters the gaps. We
    use five nodes for degree at most four in theta and three nodes for
    degree at most two in z.
    """
    grid = (F(0), F(1, 4), H)
    count = 0
    for f in product(grid, repeat=3):
        for e in product((1, 2, 3), repeat=3):
            # Only the first tuple is polynomial. Pi and |m_ij| are not interpolated.
            check(raw(f, e, H) == channel_data(f, e)[0], "symmetrized identities")
            count += 1
    # Two-terminal Eq. (B21) after multiplying by delta^2. No division at ties.
    for a, b in product(grid, repeat=2):
        m, e2, coeff = raw((a, a, b), (1, 1, 2), H)
        check((m, e2, coeff[2]) == (a-b, a+b-2*a*b, a-b), "B21")
        check(sum(coeff) == 0, "entropy coefficients")
    fixed = 0
    for theta, z in product((F(i, 4) for i in range(5)), grid):
        d = (2*theta-1)/3
        factor = 1+3*d*d
        f = (H, H, (1-z)/2)
        for sign in (1, -1):
            s, t = sign*(1+d), sign*(1-d)
            m, e2, a = raw(f, (3-s, 3-t, 3), theta)
            check((m, e2, a[2]) == (sign*z*factor/2, factor/2, z/2),
                  "fixed-entropy boundary")
            check(2*m*m == z*z*factor*e2, "boundary C")
            fixed += 1
    # With x_i=x_*+h*r_i, use f_i=f_*-v*h*r_i+O(h^2).
    # The leading S coefficient divided by v is -sum r_i*(r_{i+step}-r_i).
    forward, backward = (-1, -1, 2), (-2, 1, 1)
    for theta in (F(i, 4) for i in range(5)):
        r = [theta*a+(1-theta)*b for a, b in zip(forward, backward)]
        r2 = sum(x*x for x in r)
        check(sum(r) == 0 and 2*r2 == 9+3*(2*theta-1)**2, "bias identity")
        for step in (1, -1):
            h2 = -sum(x*(r[(i+step) % 3]-x) for i, x in enumerate(r))
            check(2*h2 == 3*r2, "leading entropy")
        check(sum(x*x for x in forward) == sum(x*x for x in backward) == 6,
              "equilibrium variance")
    return dict(tpm_grid=count, two_terminal_grid=9, fixed_entropy_grid=fixed,
                bias_grid=5, boundary_C="z^2*(1+(2*theta-1)^2/3)",
                near_equilibrium_ratio="3/(3+(2*theta-1)^2)")


def verify_witnesses():
    out = {"identities": interpolation()}
    check(log_bounds(2)[1] < F(7, 10), "log(2)")
    for key, theta, coeff in (("forward", F(1), F(142, 255)),
                              ("biased", F(9, 10), F(242, 425)),
                              ("biased_3_4", F(3, 4), F(10, 17))):
        rec, c, lo, hi = physical((2, 4, 16), (3, 2, 1), theta)
        check(sum(k*F(b) for k, b in zip((1, 2, 4), rec["S_coefficients"])) == coeff,
              "S as multiple of ln 2")
        # sqrt(C) atanh(sqrt(C)) > C + C^2/3. Thus S below that
        # polynomial implies a strict violation without solving for g.
        check(hi < coeff*F(7, 10) < c+c*c/3 and 0 < c < 1, "biased violation")
        if theta >= F(9, 10):
            check(coeff*F(7, 10) < c, "linear criterion")
        rec["S_log2_factor"] = str(coeff)
        out[key] = rec
    q0 = (F(5, 4), 31, F(3, 2), 63)
    eps0 = (2, 9, 1, 10)
    for key, q, e in (("n4", q0, eps0), ("n5_plus", q0+(64,), eps0+(10,))):
        rec, c, lo, hi = physical(q, e, H)
        check(c > 1 and F(rec["R"]) < 1, "N-cycle violation")
        out[key] = rec
    # Insert sites with gap 10 and q strictly between 63 and 64. In the
    # analytic construction, all new internal work coefficients are zero.
    for n in (6, 7, 11, 23, 128):
        q = q0[:3]+tuple(63+F(j, n-4) for j in range(n-3))
        m, e2, _ = raw([F(1)/(1+x) for x in q], eps0+(10,)*(n-4), H, False)
        check(str(m) == out["n5_plus"]["mean"] and str(e2) == out["n5_plus"]["second"],
              "padding identity")
    out["n5_plus"]["padding_checks"] = [6, 7, 11, 23, 128]
    q, e = (F(1001, 1000), F(8), F(14)), (1, 10, 11)
    rec, c, lo, hi = physical(q, e, H)
    f = [1/(1+x) for x in q]
    (m, e2, _), pi, absolute = channel_data(f, e)
    check((str(m), str(e2)) == (rec["mean"], rec["second"]) and absolute == abs(m),
          "channel agreement and kappa=1")
    pivot = F(519, 625)
    check(pi > pivot**2 and hi < F(2469, 2500) < scaled_atanh(pivot)[0],
          "unconstrained channel bound below floor")
    certify_above_floor(c, lo)
    rec.update(Pi=str(pi), kappa="1", pivot=str(pivot), channel_R=str(2/pi-1))
    out["channel"] = rec
    return out


# Independent path enumeration and logarithm enclosures

HALF = F(1, 2)
EDGES = ((1, 2), (2, 0), (0, 1))


@lru_cache(None)
def log_interval(r):
    """Reduce r=2^j*h. Sum -log(1-z) through degree 100 at z=1-1/h."""
    def series(z):
        assert 0 <= z <= HALF
        lower = sum(z**k/k for k in range(1, 101))
        return lower, lower + z**101/(101*(1-z))

    r = F(r)
    assert r >= 1
    j = r.numerator.bit_length() - r.denominator.bit_length()
    if r < (1 << j):
        j -= 1
    h = r/(1 << j)
    assert 1 <= h < 2
    return tuple(a+j*b for a,b in zip(series(1-1/h), series(HALF)))


def atanh_product(t):
    assert 0 <= t < 1
    return tuple(t*w/2 for w in log_interval((1+t)/(1-t)))


def entropy(q, coeff):
    low = high = F(0)
    for a, t in zip(coeff, q, strict=True):
        lo, hi = log_interval(t)
        low += min(a*lo, a*hi)
        high += max(a*lo, a*hi)
    assert 0 < low <= high
    return low, high


def floor_between(bounds, left, right):
    """Prove left < floor(S) < right via two outward rational square roots."""
    assert 1 < left < right
    unit = 1 << 70
    def root(value):
        c = 2/(1+value)
        return isqrt(c.numerator*unit**2//c.denominator)
    low = F(root(right)+1, unit)
    high = F(root(left), unit)
    assert atanh_product(low)[1] < bounds[0] <= bounds[1] < atanh_product(high)[0]


def paths(q, eps, theta=HALF, boundary=False):
    """Yield direction, input, change, work, conditional likelihood ratio,
    conditional input probability, and labeled mass for every pair of paths.
    """
    size = len(q)
    assert size == len(eps) and 0 <= theta <= 1 and min(eps) > 0
    if boundary:
        assert min(q) >= 1
    else:
        assert min(q) > 1
        logs = [log_interval(x) for x in q]
        assert all(logs[i-1][1]*eps[i] < logs[i][0]*eps[i-1] for i in range(1,size))
    denom = prod(1+x for x in q)
    probs = {s: prod(q[i] for i in range(size) if s[i] == 0)/denom
             for s in product((0,1), repeat=size)}
    assert len(probs) == 2**size and min(probs.values()) > 0 and sum(probs.values()) == 1
    for n,p in probs.items():
        for d,r in ((1,theta),(-1,1-theta)):
            m = n[-d:]+n[:-d]
            assert m[d:]+m[:d] == n
            delta = tuple(x-y for x,y in zip(m,n))
            assert sum(delta) == 0
            work = sum(e*(x-y) for e,x,y in zip(eps,m,n))
            assert work + sum(-e*a for e,a in zip(eps,delta)) == 0
            rat = prod(x**a for x,a in zip(q,delta))
            assert p/probs[m] == rat
            mass = r*p
            if 0 < r < 1:
                assert mass / ((1-r)*probs[m]) == rat*r/(1-r)
            yield d,n,delta,work,rat,p,mass


def moments(distribution):
    assert sum(distribution.values()) == 1
    mean = sum(w*p for w,p in distribution.items())
    second = sum(w*w*p for w,p in distribution.items())
    var = sum((w-mean)**2*p for w,p in distribution.items())
    assert mean != 0 and var == second-mean**2 > 0
    return dict(mean=mean, second=second, variance=var, R=var/mean**2)


def law(q, eps, theta=HALF):
    q, eps = tuple(map(F,q)), tuple(map(F,eps))
    raw = list(paths(q,eps,theta))
    assert len(raw) == (2 << len(q))
    distribution = defaultdict(F)
    means = {1:F(0), -1:F(0)}
    coeff = [F(0)]*len(q)
    for d,n,delta,w,rat,p,mass in raw:
        distribution[w] += mass
        means[d] += p*w
        for i,a in enumerate(delta):
            coeff[i] += a*mass
    row = moments(distribution)
    assert row["mean"] == theta*means[1] + (1-theta)*means[-1]
    row.update(q=q, epsilon=eps, theta=theta, directional_means=[means[1],means[-1]],
               S_coefficients=coeff)
    return row, raw, entropy(q,coeff)


def scope():
    tie, rows, _ = law((2,2,8),(3,2,1))
    tied = [(w,p) for _,_,a,w,r,_,p in rows if r == 1 and a[0] != 0 and a[2] == 0]
    assert sum(w*p for w,p in tied) == 0
    loss = sum(w*w*p for w,p in tied)
    assert loss == F(2,9) and tie["second"]-loss == F(25,27)
    assert (tie["mean"],tie["second"],tie["R"]) == (F(-1,3),F(31,27),F(28,3))
    tie.update(edge_second=loss,zero_entropy_mass=sum(p for _,_,_,_,r,_,p in rows if r == 1),
               fixed_mass=sum(p for _,_,a,_,_,_,p in rows if not any(a)))
    assert tie["zero_entropy_mass"]-tie["fixed_mass"] == loss
    base, rows, _ = law((2,3,4),(3,2,1))
    counts = defaultdict(F)
    for _,n,_,_,_,_,p in rows:
        counts[sum(n)] += p
    even = moments(counts)
    assert (even["mean"],even["variance"],even["R"]) == (F(47,60),F(2051,3600),F(2051,2209))
    even.update(q=base["q"],epsilon=base["epsilon"],S_coefficients=base["S_coefficients"],
                observable="sum of input bits")
    return tie, even


def longer_cycles():
    q = (F(5,4),31,F(3,2),63)
    eps = (2,9,1,10)
    row, raw, bounds = law(q,eps)
    weights = [p for *_,p in raw]
    assert (len(raw),min(weights),max(weights)) == (32,F(1,23040),F(651,4096))
    values = [-16,-9,-8,-7,-1,0,1,7,8,9,16]
    nums = [30,477,1432,955,1810,58606,2326,23684,43718,20034,31248]
    histogram = defaultdict(F)
    for _,_,_,w,_,_,p in raw:
        histogram[w] += p
    assert histogram == dict(zip(values,(F(n,184320) for n in nums)))
    assert row["directional_means"] == [F(2281,360),F(18421,2880)]
    assert row["S_coefficients"] == [F(-485,1152),F(563,1440),F(-241,640),F(1171,2880)]
    assert (row["mean"],row["second"],row["variance"],row["R"]) == (
        F(12223,1920), F(6884803,92160), F(41996797,1228800), F(125990391,149401729))
    assert F("2.780552739") < bounds[0] <= bounds[1] < F("2.780552741")
    floor_between(bounds,F("1.029734189"),F("1.029734191"))
    row.update(work=values,numerators=nums,denominator=184320,
               min_mass=min(weights),max_mass=max(weights),path_count=len(raw))
    simpler, raw, _ = law((F(4,3),27,F(5,3),55),(1,7,1,7))
    assert all(w == 6*(n[0]-n[1]+n[2]-n[3]) for _,n,_,w,_,_,_ in raw)
    assert (simpler["mean"],simpler["variance"],simpler["R"]) == (F(9,2),F(153,8),F(17,18))
    lengths = list(range(5,11))
    for n in lengths:
        qn = q[:3]+tuple(63+F(j,n-4) for j in range(n-3))
        pad, raw, _ = law(qn,eps[:3]+(10,)*(n-3))
        assert (pad["mean"],pad["second"],pad["R"]) == (
            F(158923,24960),F(447540547,5990400),F(21287696959,25256519929))
    return row,simpler,dict(lengths=lengths,path_count=sum(2 << n for n in lengths),
                            mean=pad["mean"],second=pad["second"],R=pad["R"])


def biases():
    results = {}
    for theta,value in zip((F(0),HALF,F(3,4),F(9,10),F(1)),
                           (F(17951,2704),F(1234,245),F(189569,44521),
                            F(1062734,279841),F(19627,5618))):
        row, _, bounds = law((2,4,16),(3,2,1),theta)
        coeff = sum(a*k for a,k in zip(row["S_coefficients"],(1,2,4)))
        assert coeff == (174-32*theta)/255
        assert row["mean"] == -(104+2*theta)/255
        assert row["second"] == (108-42*theta)/85 and row["R"] == value
        c = 2*row["mean"]**2/row["second"]
        if theta <= HALF:
            # The rational upper square root gives an upper bound for H(C).
            unit = 1 << 70
            t = F(1+isqrt(c.numerator*unit**2//c.denominator),unit)
            assert c < t**2 and atanh_product(t)[1] < bounds[0]
            side = "above"
        else:
            assert 0 < c < 1 and bounds[1] < coeff*F(7,10) < c+c*c/3
            side = "below"
        row.update(S_log2_factor=coeff,side=side)
        results[str(theta)] = row
    return results


def bias_boundary():
    """Interpolate the boundary formulas in b=2*theta-1 and z=1-2 f(U).
    In a labeled probability the dependences on b and z are affine.
    Work is affine in b. Thus E[W], E[W^2] have b-degree at most 2,3
    and z-degree at most 1. Differentiating the path density in the last
    log gap multiplies it by f(U)-n_3, raising z-degree by at most one.
    The implicit function theorem and continuity enter in the written proof.
    """
    checks = 0
    for v,b,z in product((1,-1),(F(i,2) for i in range(-2,3)),(F(1,5),HALF,F(4,5))):
        theta = (1+b)/2
        eps = (3-v*(1+b/3),3-v*(1-b/3),F(3))
        e1,e2,e3 = eps
        # Positive affine quantities on [-1,1], including the two endpoints.
        assert min(eps)>0 and 2*e1-e2 == 3-v*(1+b) >= 1
        assert e1-e2 == -2*b*v/3 and v*(e3-e1)>0 and v*(e3-e2)>0
        assert len(set(eps)) == (3 if b else 2)
        q = (F(1),F(1),(1+z)/(1-z))
        f = (1-z)/2
        mean = second = coeff = derivative = F(0)
        for _,n,delta,w,_,_,p in paths(q,eps,theta,boundary=True):
            mean += p*w
            second += p*w*w
            coeff += p*delta[2]
            derivative += p*delta[2]*(f-n[2])
        factor = 1+b*b/3
        assert mean == v*z*factor/2 and second == factor/2 and v*mean > 0
        assert coeff == z/2 and derivative == f*(1-f) > 0
        assert second/mean**2 == 2/(z*z*factor)
        assert (second/mean**2 < 2/(z*z)) == (b != 0)
        checks += 1
    return dict(grid=checks,mean="v*z*(1+b^2/3)/2",second="(1+b^2/3)/2",
                beta_order_margin="2*epsilon_1-epsilon_2=3-v*(1+b)>=1",
                entropy_derivative="z/2+U*f(U)*(1-f(U))")


def edge_example(engine):
    q = tuple(map(F,(F(1001,1000),8,14)))
    f = [1/(1+x) for x in q]
    eps = tuple(f) if engine else (1,10,11)
    row, raw, bounds = law(q,eps)
    amplitudes = {}
    changes = defaultdict(F)
    odd = defaultdict(F)
    for _,_,delta,_,rat,_,mass in raw:
        # Every nontrivial transfer is read directly from one trajectory.
        j = (rat-1)/(rat+1)
        changes[delta] += mass
        odd[j] += mass
        assert amplitudes.setdefault(delta,j) == j
    assert len(changes)==7 and sum(changes.values())==1
    assert all(amplitudes[tuple(-a for a in d)] == -v for d,v in amplitudes.items())
    p0 = changes[(0,0,0)]
    z = [1-2*t for t in f]
    assert p0 == prod(f)+prod(1-t for t in f) == (1+sum(z[i]*z[j] for i,j in EDGES))/4
    assert p0 == odd[0] == F(12568,30015) < HALF
    amp, weights, means = [], [], []
    for i,j in EDGES:
        d = tuple(int(k==i)-int(k==j) for k in range(3))
        plus,minus = changes[d],changes[tuple(-v for v in d)]
        assert plus == f[j]*(1-f[i])/2 and minus == f[i]*(1-f[j])/2
        assert amplitudes[d] == (q[i]-q[j])/(q[i]+q[j])
        amp.append(amplitudes[d])
        weights.append(2*(plus+minus))
        means.append((plus-minus)*(eps[i]-eps[j]))
    assert amp == [F(-3,11),F(1857,2143),F(-6999,9001)]
    circulation = sum(amp)
    assert circulation == F(-38991429,212180573)
    pi = sum(t*t*s for t,s in zip(amp,weights))
    projection = pi-circulation**2/sum(1/s for s in weights)
    assert pi == F(487979352646,707622210955)
    assert projection == F(7658377016344,11159368252345)
    odd_mom = moments(odd)
    assert odd_mom["mean"] == odd_mom["second"] == pi/2
    assert odd_mom["R"] == 2/pi-1 == F(463632534632,243989676323)
    left, right, sep = F(83,100), F(519,625), F(2469,2500)
    assert projection < left**2 < right**2 < pi
    assert atanh_product(left)[1] < bounds[0] <= bounds[1] < sep < atanh_product(right)[0]
    assert sep-bounds[1] > F(326,10**7) and atanh_product(right)[0]-sep > F(973,10**7)
    floor_between(bounds,F("1.900617"),F("1.900619"))
    assert sum(means) == row["mean"]
    kappa = sum(map(abs,means))/abs(row["mean"])
    assert kappa == 1
    mf,mb = row["directional_means"]
    fba = (mf-mb)**2/(4*row["mean"]**2)
    rhs20 = 1/odd_mom["mean"]-1+fba
    rhs23 = 2*kappa**2/pi-1
    rhs24 = 2/pi-1
    assert rhs23 == rhs24 <= rhs20 < 2/right**2-1 < 2/left**2-1 < 2/projection-1 < row["R"]
    if engine:
        assert max(means)<0 and mf==mb==F(-153412891,900900225)
        assert fba==0 and rhs20==rhs23==rhs24
        assert row["R"] == F(45270774116026799,23535515124977881)
    else:
        assert min(means)>0 and (mf,mb)==(F(23665,6003),F(39328,10005))
        assert fba == F(116281,55841943481)
        assert row["R"] == F(107447240309,55841943481)
    row.update(Pi=pi,Q=projection,amplitudes=amp,circulation=circulation,p0=p0,
               odd_mean=odd_mom["mean"],odd_second=odd_mom["second"],odd_R=odd_mom["R"],
               FBA=fba,kappa=kappa,lower_pivot=left,upper_pivot=right,separator=sep,
               source20=rhs20,source23=rhs23,source24=rhs24)
    return row


def encode(value):
    if isinstance(value,F):
        return str(value)
    if isinstance(value,dict):
        return {k:encode(v) for k,v in value.items()}
    if isinstance(value,(list,tuple)):
        return [encode(x) for x in value]
    return value


def verify_contrasts():
    tie, even = scope()
    n4, simple4, padded = longer_cycles()
    return encode(dict(tie=tie,even=even,n4=n4,simple4=simple4,padded=padded,
                       biases=biases(),distinct_bias=bias_boundary(),
                       channel=edge_example(False),engine=edge_example(True)))


# Retained scale, Gram matrix, interpolation and cycle bounds

def require(truth, label):
    if not truth:
        raise ArithmeticError(label)


class Poly:
    """Integer polynomial. A monomial is a sorted string of variable names."""
    def __init__(self, x):
        if isinstance(x, dict):
            self.c = {m: v for m, v in x.items() if v}
        elif isinstance(x, str):
            self.c = {x: 1}
        elif isinstance(x, int):
            self.c = {"": x} if x else {}
        else:
            raise TypeError(type(x))

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Poly) else Poly(x)

    def __add__(self, other):
        c = self.c.copy()
        for m, v in self.coerce(other).c.items():
            c[m] = c.get(m, 0) + v
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -v for m, v in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        c = Counter()
        for m, v in self.c.items():
            for n, w in self.coerce(other).c.items():
                c["".join(sorted(m+n))] += v*w
        return Poly(dict(c))

    __rmul__ = __mul__

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "negative power")
        return prod([self]*n, start=Poly(1))

    def partial(self, symbol):
        return Poly({m.replace(symbol, "", 1): m.count(symbol)*v
                     for m, v in self.c.items() if symbol in m})


def identities():
    proved = []

    def eq(label, left, right):
        diff = Poly.coerce(left) - right
        require(not diff.c, (label, diff.c))
        proved.append(label)

    # a=z_min, b and c relative polarizations. T=m+n, A=(1-a^2)/(2L).
    a, b, c, u = map(Poly, "abcu")
    m, n = 1+a*b, 1+a*c
    L, T = m*n, m+n
    h, p, D = 1-b*c, b*c, (c-b)**2
    eq("Lambda=AT", 2*L-a*((a+b)*n+(a+c)*m), (1-a*a)*T)
    eq("Lambda<=1-a^2", 2*L-T, a*(b+c+2*a*b*c))
    eq("span", h*h-D, (1-b*b)*(1-c*c))
    B, G = (3-h)*L+(1+h)*T, L+h*T  # rho=B/G
    eq("projected norm Q/A", (D+h*(m*c*c+n*b*b))*G-D*p*p*L, h*(T*p*G+D*B))
    eq("rho<=2alpha", (5+h)*G-(1+2*h)*B, (1-h)**2*(2*L-T))
    eq("1-p-alpha*D positive", 2*(1+2*h)*(1-p)-(5+h)*D,
       h*p*(2+h)+(5+h)*(h*h-D))
    Z, y = 1-u*p, u*D
    eq("kernel denominator", (1-u*b*b)*(1-u*c*c), Z*Z-y)
    eq("kernel edge sum", Z*(m*c*c*(1-u*b*b)+n*b*b*(1-u*c*c)),
       T*p*(Z*Z-y) + D*(1+(T-1)*u*p))
    eq("kernel numerator lower bound", 1+(T-1)*u*p-(2-Z), (T-2)*u*p)
    # Q/(A(1-uQ/Lambda)) = T*p/Z + (D/Z) rho/(Z-y*rho/T).
    eq("scaled comparator", Z*(T*p*G+D*B)*T, T*p*(Z*G*T-y*B)+D*B*T)
    alpha, rho, z, Y, t = map(Poly, "ARZYT")
    eq("scaled comparator upper bound",
       2*alpha*(z*t-Y*rho)-rho*t*(z-alpha*Y),
       z*t*(2*alpha-rho)+alpha*Y*rho*(t-2))
    # The remaining endpoint inequality is independently checked by polynomials().
    # At b=c: t=(0,c,-c), eta=(0,1,-1), sigma_2+sigma_3=Lambda.
    lam, w = map(Poly, "LW")
    eq("sharp face Q", (m+m)*b*b, 2*(1+a*b)*b*b)
    eq("sharp face 2*mean", w*b+(lam-w)*(-b)*(-1), lam*b)
    eq("sharp face 2*second", w+(lam-w), lam)
    eq("sharp face precision", (lam*b)**2, lam*b*b*lam)
    eq("sharp face kernel", w*b*b+(lam-w)*b*b, lam*b*b)
    # In the unscaled integral z=sqrt(Q/Lambda). The normalization
    # z^2=Q/Lambda gives the factor Lambda in front of H(z^2).
    eq("scaled integral numerator", (lam*z*z)*(1-u*z*z), lam*(z*z-u*z**4))

    # F(t,d,r)=(1-d t^2)(r^2-d)/(1-r^2 t^2).
    t, s, d, r, A = map(Poly, "tsdrH")
    eq("F difference square",
       (1-d*t*t)*(r*r-d)*(1-r*r*s*s)-(1-d*s*s)*(r*r-d)*(1-r*r*t*t),
       (t*t-s*s)*(r*r-d)**2)
    # A(r)=artanh(rt)/t. Check the derivative after clearing its denominator.
    primitive = (1-d*t*t)*((1-d*t*t)*A-r)
    eq("primitive of t^2 F", (1-r*r*t*t)*primitive.partial("r")+primitive.partial("H"),
       t*t*(1-d*t*t)*(r*r-d))
    # At r=1, D(t)=(A-1)/(t^2 A). Thus integral F=(1-d*t^2)*A*(D(t)-d).
    eq("F integral endpoint", (1-d*t*t)*((1-d*t*t)*A-1),
       (1-d*t*t)*(A-1-d*t*t*A))
    eq("F zero baseline", (r**3-3*d*r).partial("r"), 3*(r*r-d))
    eq("D(t)<1 integrand", 1-r*r*t*t-(1-t*t), t*t*(1-r*r))
    eq("D(t)<1 endpoint", t*t*A-(A-1), 1-(1-t*t)*A)
    eq("positive F prefactor", 1-d*t*t, 1-d+d*(1-t*t))
    # Evaluate the square at s=0, d=1/3. Its integral is positive for t>0.
    eq("D lower endpoint", (3-t*t)*(3*r*r-1)-3*(3*r*r-1)*(1-r*r*t*t),
       t*t*(3*r*r-1)**2)
    Ds, Dt = map(Poly, "UV")
    # s=tanh g(S), t=tanh g(S/Lambda). The common reciprocal entropy cancels.
    eq("scaled entropy cancellation",
       s*s - lam*t*t, s*s*(1-lam*t*t*A)-lam*t*t*(1-s*s*A))
    eq("additive separation", 3*(Dt-lam*Ds)-(1-lam),
       3*(Dt-Ds)+(1-lam)*(3*Ds-1))
    eq("minimum polarization deficit", (1-lam)*(1-a*a)-lam*a*a, 1-a*a-lam)
    # a=(q-1)/(q+1) gives a^2/(1-a^2)=(q-1)^2/(4q)=sinh^2(log(q)/2).
    q = Poly("q")
    eq("hyperbolic conversion", (q+1)**2-(q-1)**2, 4*q)

    # All-length proof. Summing the two-index Cauchy identity over i<j
    # proves the arbitrary finite version. Its diagonal cancels separately.
    x, y, z, w, v, k = map(Poly, "xyzwvk")
    eq("mixture variance", 2*(x*x+y*y+z+w)-(x+y)**2,
       2*(z+w)+(x-y)**2)
    eq("directed differences", v*x+(-v)*y, v*(x-y))
    eq("reindexed conditional variance", v**2*x+(-v)**2*y, v**2*(x+y))
    eq("Cauchy diagonal", (x*y)**2, x**2*y**2)
    eq("Cauchy off-diagonal", x*x*w*w+y*y*z*z-2*x*y*z*w, (x*w-y*z)**2)
    eq("weighted Cauchy pair", (x*v)**2*w*w + (y*k)**2*z*z - 2*x*y*z*w*v*k,
       (v*x*w-k*y*z)**2)
    eq("Bernoulli edge", 2*x*(1-x)+2*y*(1-y)-(x-y), x*(1-2*x)+y*(1-2*y)+2*y)
    eq("edge ratio after clearing", 2*(x-y)*(x*(1-x)+y*(1-y))-(x-y)**2,
       (x-y)*(x*(1-2*x)+y*(1-2*y)+2*y))
    eq("variation via rises", x+y, 2*x-(x-y))
    eq("variation via falls", x+y, 2*y+(x-y))
    eq("count obstruction", (k+1)+(k+1)-(2*k+1), 1)
    # k independent donors, each limiting occupation 1/2. The two orientations
    # have the same first two moments, so the conditional-mean term vanishes.
    eq("limiting second moment times four", 2*k+k*(k-1), k*k+k)
    eq("limiting reciprocal", (k*k+k-k*k)*k, k*k)
    return proved


TRIANGLES = ((1, 2, 0), (2, 0, 1), (0, 1, 2))
TRIPLES = tuple(product((0, 1), repeat=3))


def gram(num, den):
    """Compute 2*b^T G^(-1) b directly in the two-coordinate path basis.

    Each q is num/den. All probabilities have the common denominator 2*D.
    The returned precision is N/(D*J), where J is the integer Gram determinant.
    """
    D = prod(x+y for x, y in zip(num, den))
    b0 = b1 = aa = ab = bb = mass = 0
    for bits in TRIPLES:
        p = ((den[0] if bits[0] else num[0])*(den[1] if bits[1] else num[1])*
             (den[2] if bits[2] else num[2]))
        for step in (1, -1):
            x, y = bits[-step]-bits[0], bits[1-step]-bits[1]
            mass += p
            b0 += p*x
            b1 += p*y
            aa += p*x*x
            ab += p*x*y
            bb += p*y*y
    J = aa*bb-ab*ab
    N = b0*b0*bb-2*b0*b1*ab+b1*b1*aa
    require(mass == 2*D and aa > 0 and J > 0, "path normalization or Gram matrix")
    return D, J, N, (b0, b1, aa, ab, bb)


def bernstein(v, d, N, J, W):
    """Check the cubic numerator for every 0<=u<=1 by integer control points.

    v=D*sigma, d=D*delta, W=D*Lambda or D. Clear positive denominators
    using (W*J-u*N) and v_i^2-u*d_i^2. Return the bisection count,
    or -1 for an identically zero polynomial.
    """
    a, b = [x*x for x in v], [x*x for x in d]
    require(0 < N < W*J and all(x > y for x, y in zip(a, b)), "kernel poles")
    # U = sum_i v_i*d_i^2 prod_{j!=i} (v_j^2-u*d_j^2), V = product over all.
    u0 = u1 = u2 = v1 = v2 = 0
    for i, j, k in TRIANGLES:
        u0 += v[i]*b[i]*a[j]*a[k]
        u1 -= v[i]*b[i]*(a[j]*b[k]+b[j]*a[k])
        u2 += v[i]*b[i]*b[j]*b[k]
        v1 -= b[i]*a[j]*a[k]
        v2 += a[i]*b[j]*b[k]
    v0, v3 = prod(a), -prod(b)
    c0 = W*J*u0 - W*N*v0
    c1 = W*J*u1 - N*u0 - W*N*v1
    c2 = W*J*u2 - N*u1 - W*N*v2
    c3 = -N*u2 - W*N*v3
    if c0 == c1 == c2 == c3 == 0:
        return -1
    # Three times the Bernstein ordinates of a degree-three polynomial.
    h = (3*c0, 3*c0+c1, 3*c0+2*c1+c2, 3*(c0+c1+c2+c3))
    require(h[0] >= 0 and h[3] > 0, "nonpositive right endpoint")
    if min(h) >= 0:
        return 0
    # de Casteljau subdivision at 1/2. Multiply through by 8.
    p, q, r, s = h
    mid = p+3*q+3*r+s
    left = 8*p, 4*(p+q), 2*(p+2*q+r), mid
    right = mid, 2*(q+2*r+s), 4*(r+s), 8*s
    require(mid > 0 and min(left+right) >= 0, "Bernstein split")
    return 1


def grid():
    q = tuple(map(F, ("1", "1.000000000000001", "1.001", "1.01", "1.2",
                            "1.5", "2", "4", "7", "8", "11", "14", "100", "1000000",
                            "1000000000000000")))
    counts = Counter()
    rng = Random(170163)
    for row in product(q, repeat=3):
        num = [x.numerator for x in row]
        den = [x.denominator for x in row]
        D, J, N, (b0, b1, aa, ab, bb) = gram(num, den)
        denf = [x+y for x, y in zip(num, den)]
        v = [(num[i]*den[j]+num[j]*den[i])*denf[k] for i, j, k in TRIANGLES]
        d = [(num[i]*den[j]-num[j]*den[i])*denf[k] for i, j, k in TRIANGLES]
        require(J == sum(v[i]*v[j] for i, j, _ in TRIANGLES), "Gram determinant")
        require(N == sum(v[k]*(d[i]-d[j])**2 for i, j, k in TRIANGLES), "projected optimum")
        x, y = (rng.randrange(-10000, 10001) for _ in range(2))
        require((x*b0+y*b1)**2*J <= N*(aa*x*x+2*ab*x*y+bb*y*y), "signed potential")
        i, j, k = sorted(range(3), key=row.__getitem__)
        if row[i] == row[k]:
            require(N == 0, "equilibrium optimum")
            counts["equilibrium"] += 1
            continue
        if row[i] > 1:
            counts["interior_nonequilibrium"] += 1
            counts["interior_distinct"] += int(row[i] < row[j] < row[k])
        else:
            counts["boundary_nonequilibrium"] += 1
        # v_i corresponds to the edge opposite vertex i.
        W = v[j]+v[k]
        require(W*denf[i]**2 <= D*(4*num[i]*den[i]), "Lambda upper bound")
        require(0 < N < W*J <= D*J, "scaled norm bound")
        old = bernstein(v, d, N, J, D)
        new = bernstein(v, d, N, J, W)
        require((old < 0) == (row[i] == 1 and (row[i] == row[j] or row[j] == row[k])),
                "unscaled kernel equality")
        require((new < 0) == (row[j] == row[k] or row[i] == row[j] == 1),
                "retained-scale kernel equality")
        counts["original_zero"] += int(old < 0)
        counts["scaled_zero"] += int(new < 0)
        counts["original_split"] += int(old > 0)
        counts["scaled_split"] += int(new > 0)
    require([counts[name] for name in ("equilibrium", "interior_nonequilibrium", "interior_distinct",
                                        "boundary_nonequilibrium", "original_zero", "scaled_zero")]
            == [15, 2730, 2184, 630, 84, 357], "grid census")
    return {"triples": len(q)**3, "q": list(map(str, q)), "seed": 170163, **counts}


def interpolate(data, shape):
    """Tensor Newton interpolation on the integer box starting at zero.

    All divided finite differences are integral because we reconstruct
    integer polynomials. Convert the falling factorials into ordinary powers.
    """
    out = list(data)
    stride = 1
    for n in reversed(shape):
        falling = [[1]]
        for j in range(1, n):
            a = falling[-1]
            falling.append([x-(j-1)*y for x, y in zip([0]+a, a+[0])])
        for start in range(0, len(out), stride*n):
            for offset in range(start, start+stride):
                x = out[offset:offset+stride*n:stride]
                c = [0]*n
                for j, basis in enumerate(falling):
                    factor, remainder = divmod(x[0], factorial(j))
                    require(remainder == 0, "nonintegral Newton coefficient")
                    if factor:
                        for i, value in enumerate(basis):
                            c[i] += value*factor
                    x = [b-a for a, b in zip(x, x[1:])]
                out[offset:offset+stride*n:stride] = c
        stride *= n
    return out


def census(data):
    """Classify the cubic groups and test every exceptional linear term."""
    blocks = {}
    for index, e in enumerate(product(range(16), repeat=3)):
        c = tuple(data[4*index:4*index+4])
        if any(c):
            blocks[e] = c
    total = sum(sum(x != 0 for x in c) for c in blocks.values())
    special = equal = 0
    for e, (a, b, c, d) in blocks.items():
        require(sum(e) <= 15, "degree bound")
        require(min(a, c, d) >= 0, ("negative outer coefficient", e))
        if b < 0:
            special += 1
            gap = 27*d*a*a - 4*(-b)**3
            require(gap >= 0, ("failed AM-GM test", e))
            if gap == 0:
                require((b, c, d) == (-3*a, 0, 4*a), "exceptional cubic")
                equal += 1
    return blocks, {"terms": total, "cubics": len(blocks), "amgm": special,
                    "amgm_equality": equal}


def universal():
    """A separate all-parameter check using the raw 2-by-2 Gram determinant.

    The triangle is q=(1+A,1+A+B,1+A+B+C). Degrees in A,B,C are at
    most 15 each. D and W have degree 3, J degree 4, N degree 6, F_i
    degree 2, and the edge sum degree 8. Every raw Gram or mean entry has
    degree <=2 because the sole degree-three input weight is the fixed 000.
    In w=u/(1-u) the degree is 3. With weight D or W and H=weight*J,
    K-Q/(1-u*Q*D/weight) is multiplied by D*(H+w*(H-N))*prod(F)/(1+w).
    """
    numer, gaps, scaled_gaps, base, scaled = [], [], [], [], []
    for a, b, c in product(range(16), repeat=3):
        q = (1+a, 1+a+b, 1+a+b+c)
        D, J, N, _ = gram(q, (1, 1, 1))
        v = [(q[i]+q[j])*(1+q[k]) for i, j, k in TRIANGLES]
        W = v[1]+v[2]
        numer.append(N)
        gaps.append(D*J-N)
        scaled_gaps.append(W*J-N)
        for w in range(4):
            F = [(q[i]+q[j])**2+4*w*q[i]*q[j] for i, j, _ in TRIANGLES]
            U = sum(v[k]*(q[i]-q[j])**2*F[i]*F[j] for i, j, k in TRIANGLES)
            for weight, record in ((D, base), (W, scaled)):
                H = weight*J
                record.append((H+w*(H-N))*U-weight*N*prod(F))
    def positive(a):
        c = interpolate(a, (16, 16, 16))
        require(min(c) >= 0, "coefficient positivity")
        return c, sum(v > 0 for v in c)
    num, nn = positive(numer)
    gap, ng = positive(gaps)
    sgap, ns = positive(scaled_gaps)
    require(nn == 55 and ng == 91 and num[2] > 0 and num[32] > 0 and gap[0] > 0 and sgap[0] > 0,
            "projection and denominator signs")
    blocks, record = census(interpolate(base, (16, 16, 16, 4)))
    require(record == {"terms":1814, "cubics":539, "amgm":30, "amgm_equality":4},
            "unscaled cubic counts")
    require(blocks[2,4,0] == blocks[2,0,4] == (0,3072,6144,3072), "interior groups")
    require(blocks[0,1,5] == (0,1536,3072,1536), "boundary group")
    require(all(a or (b and c) for a,b,c in blocks), "boundary equality classes")
    new_blocks, new_record = census(interpolate(scaled, (16, 16, 16, 4)))
    require(new_record == {"terms":1092, "cubics":315, "amgm":52, "amgm_equality":4},
            "retained-scale cubic counts")
    # These nonnegative groups contain 1536*(A+B)*C^5*w*(1+w)^2.
    # For 0<u<1 the scaled residual vanishes exactly for C=0 or A=B=0.
    require(new_blocks[0,1,5] == new_blocks[1,0,5] == (0,1536,3072,1536),
            "scaled strict groups")
    require(all((a or b) and c for a,b,c in new_blocks), "scaled equality classes")
    return {"shape":[16,16,16,4], "N":nn, "H-N":ng, "scaled_H-N":ns,
            "original":record, "scaled":new_record}


def cycle(f, den, E):
    """Compare raw directional sums and the all-length proof with f_i=f[i]/den."""
    n, k = len(f), len(f)//2
    require(n >= 2 and all(0 < 2*x < den for x in f), "cycle domain")
    V = [x*(den-x) for x in f]
    d = [b-a for a,b in zip(E, E[1:]+E[:1])]
    u = [a-b for a,b in zip(f, f[1:]+f[:1])]
    A = [a+b for a,b in zip(V, V[1:]+V[:1])]
    plus = sum(x*r for x,r in zip(d,f))
    minus = -sum(d[i-1]*r for i,r in enumerate(f))
    vplus = sum(x*x*vi for x,vi in zip(d,V))
    vminus = sum(d[i-1]**2*vi for i,vi in enumerate(V))
    mean = plus+minus                         # units 1/(2 den)
    second = 2*(plus**2+vplus+minus**2+vminus)  # units 1/(2 den)^2
    var = second-mean*mean
    quadratic = sum(x*x*a for x,a in zip(d,A))
    require(mean == sum(x*r for x,r in zip(d,u)) and
            var == 2*quadratic+(plus-minus)**2, "variance reduction")
    # ell clears all denominators A_i. Cauchy: (sum d_i*u_i)^2
    # <= (sum d_i^2*A_i)(sum u_i^2/A_i).
    ell = lcm(*A)
    quotient = sum(x*x*(ell//a) for x,a in zip(u,A))
    require(mean**2*ell <= quadratic*quotient, "ring weighted Cauchy")
    rises = [x for x in u if x > 0]
    falls = [-x for x in u if x < 0]
    variation = sum(map(abs, u))
    require(sum(u) == 0 and 2*sum(rises) == variation == 2*sum(falls)
            and min(len(rises),len(falls)) <= k and variation < k*den, "ring variation")
    require(all(2*a > den*abs(x) for a,x in zip(A,u)), "Bernoulli edge signal")
    require(den*quotient <= 2*ell*variation, "ring signal estimate")
    if mean:
        require(den*quotient < 2*ell*variation and mean**2 < k*var, "strict ring bound")
    return int(mean != 0)


def rings():
    # Uniform small tensor grid on conditional occupations with an integer
    # site potential. Then signed random coefficients for lengths 3 to 32.
    tested = nonzero = 0
    for n in range(2, 7):
        for f in product((1, 2, 3), repeat=n):
            nonzero += cycle(f, 8, list(range(1,n+1)))
            tested += 1
    rng = Random(261204346)
    for n in range(3, 33):
        for _ in range(300):
            nonzero += cycle([rng.randrange(1, 32) for _ in range(n)], 64,
                             [rng.randrange(-50, 51) for _ in range(n)])
            tested += 1
    # beta_i=i/L, gaps alternating 1,L^2 (one-based indexing). In units
    # L^2-1 all coefficients are -1,0,1. The odd occupations tend to 1/2,
    # the even ones to 0. Check both directions, including the odd seam.
    for n in range(2, 129):
        k = n//2
        e = [j%2 for j in range(n)]
        for step in (-1,1):
            coefs = [e[(j+step)%n]-e[j] for j in range(n)]
            require(coefs.count(0) == n%2 and coefs.count(1) == coefs.count(-1) == k,
                    "alternating work coefficients")
            donors = coefs[::2]
            m2, v4 = sum(donors), sum(x*x for x in donors)
            require(m2 == v4 == k and k*v4 == m2*m2, "limiting binomial moments")
    return {"cycles": tested, "nonzero_mean": nonzero, "grid_lengths":[2,6],
            "signed_lengths":[3,32], "signed_probes":9000, "seed":261204346,
            "alternating_limit_lengths":[2,128], "directions_per_length":2}


def verify_strength():
    return {"identities": identities(), "gram_bernstein": grid(),
            "newton":universal(), "cycles":rings()}


# Endpoint identities, cross-checks and report

class P:
    """Sparse integer polynomials in four indeterminates, independently of Lean."""
    def __init__(self, d):
        self.d = {e: n for e, n in d.items() if n}

    @staticmethod
    def cast(x):
        if isinstance(x, P):
            return x
        assert isinstance(x, int)
        return P({(0, 0, 0, 0): x})

    def __add__(self, other):
        d = self.d.copy()
        for e, n in self.cast(other).d.items():
            d[e] = d.get(e, 0) + n
        return P(d)

    __radd__ = __add__

    def __neg__(self):
        return P({e: -n for e, n in self.d.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        d = {}
        for a, x in self.d.items():
            for b, y in self.cast(other).d.items():
                e = tuple(i+j for i, j in zip(a, b))
                d[e] = d.get(e, 0) + x*y
        return P(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        a = self.cast(1)
        for _ in range(n):
            a = a*self
        return a


def variables():
    return tuple(P({tuple(int(i == j) for i in range(4)): 1}) for j in range(4))


def polynomials():
    identities = []

    def eq(name, left, right):
        diff = P.cast(left) - right
        if diff.d:
            raise ArithmeticError((name, diff.d))
        identities.append(name)

    a, b, c, u = variables()
    m, n = 1+a*b, 1+a*c
    L, R = m*n, m+n
    p, D = b*c, (c-b)**2
    h, Z, y = 1-p, 1-u*p, u*D
    # Relative-coordinate identities after positive denominators are removed.
    eq("bias difference", (a+b)*n-(a+c)*m, (b-c)*(1-a*a))
    eq("exchange weight", L-(a+b)*(a+c), (1-a*a)*h)
    eq("outer bias", a+c-a*n, c*(n-a*(a+c)))
    eq("inner bias", a*m-(a+b), -b*(m-a*(a+b)))
    eq("span", h*h-D, (1-b*b)*(1-c*c))
    eq("twice product", 2*L-R, m*(n-1)+n*(m-1))
    eq("raw moment", m*c*c+n*b*b, R*p+D)
    eq("sum of biases", b-c+h*(c-b), (b-c)*p)
    B = (3-h)*L+(1+h)*R
    eq("projected norm", (D+h*(m*c*c+n*b*b))*(L+h*R)-D*p*p*L,
       h*(R*p*(L+h*R)+D*B))
    eq("rho comparison", (5+h)*(L+h*R)-(1+2*h)*B, p*p*(2*L-R))
    eq("kernel denominator", (1-u*b*b)*(1-u*c*c), Z*Z-y)
    eq("kernel numerator", Z*(m*c*c*(1-u*b*b)+n*b*b*(1-u*c*c)),
       R*p*(Z*Z-y)+D*(1+(R-1)*u*p))
    eq("angular plane", (b-c)+(c-a)+(a-b), 0)
    X = b*b+c*c-b*c
    eq("small entropy quadratic", (b-c)**2+c*c+b*b, 2*X)
    eq("small entropy quartic", (b-c)**4+c**4+b**4, 2*X**2)
    eq("uniform remainder scale", 4*X-3*c*c, (2*b-c)**2)
    h, u, y, Z = variables()
    T, k, p = 2*(1+2*h), 5+h, 1-h
    eq("domain positivity", T-k*h, p*(2+h))
    eq("large entropy deficit", T*(1-p)-k*y, h*p*(2+h)+k*(h*h-y))
    eq("cube difference", ((1+2*h)*(Z**3+2*h))**3-(3*h*(2+h)*Z)**3,
       (1+2*h)**3*(Z**3-h)**2*(Z**3+8*h)+27*Z**3*h*h*p**3*(1+h))

    def cleared(z, r):
        return ((2-z)*(h*h-r)+z*h*(z*z-r))*(T*z-k*r)-2*k*(z*z-r)*(h*h-r)

    M = u*h*h
    eq("left endpoint", cleared(Z, 0),
       2*Z*h*((1+2*h)*(Z**3+2*h)-3*h*(2+h)*Z))
    eq("concave interpolation", M*cleared(Z, y),
       (M-y)*cleared(Z, 0)+y*cleared(Z, M)+k*Z*p*y*M*(M-y))
    z = 1-u*p
    eq("right endpoint", cleared(z, M),
       z*(1-u)*h*p*(2*p*(1-u)**2+u*(1-u)*h*(2+5*h-h*h)
                    +u*u*h*(1+h)*(2-h)*(2+h)))
    eq("positive right bracket", 2+5*h-h*h, 2+4*h+h*(1-h))
    z, s, t, r = variables()
    # Here r=2*theta-1. Clear the denominators in the residual square.
    eq("all biases", 2*(3+r*r)*(s*s+t*t+(s-t)**2)-3*((1+r)*s+(1-r)*t)**2,
       (3*(s-t)-r*(s+t))**2)
    # Both two-value faces, and angle alignment for every z in (0,1).
    # Factors 2 are retained to keep all coefficients integral.
    for label, zz, eta in (("hot", (0, 0, z), (-1, 1, 0)),
                           ("cold", (0, z, z), (0, 1, -1))):
        pairs = ((1,2), (2,0), (0,1))
        ds = [zz[i]-zz[j] for i,j in pairs]
        ws = [1-zz[i]*zz[j] for i,j in pairs]
        eq(label+" mean", sum(d*r0 for d,r0 in zip(ds, eta)), 2*z)
        eq(label+" second", sum(v*r0*r0 for v,r0 in zip(ws, eta)), 2)
        eq(label+" aligned norm", sum(v*(r0*z)**2 for v,r0 in zip(ws, eta)), 2*z*z)
    eq("integrand derivative", (1+s*t)+(1-s*t), 2)
    eq("integrand denominator", (1+s*t)*(1-s*t), 1-s**2*t**2)
    # Exact approach families in proof_summary.md. Here a and c denote the
    # two absolute polarizations, v the physical gap perturbation. Use 4*m,
    # 4*M2 and 4*S/u. The constant terms at a=v=0 determine the ratio
    # because the limiting mean is nonzero for positive c.
    a, c, v, T = variables()
    eq("angular and entropy deficits", 2*(T-a*v), 2*T*(1-v)+2*v*(T-a))
    for face, high, sign in (("low pair",(0,0,1),1), ("high pair",(0,1,1),-1)):
        def approach(low, step):
            pol = [c if i else low for i in high]
            gap = (2+step,2,1) if sign == 1 else (2,1+step,1)
            m4 = e4 = s4 = 0
            for i,j in ((1,2),(2,0),(0,1)):
                diff = gap[i]-gap[j]
                m4 += (pol[i]-pol[j])*diff
                e4 += (1-pol[i]*pol[j])*diff**2
                s4 += (pol[i]-pol[j])*(high[i]-high[j])
            return m4,e4,s4
        m4,e4,s4 = approach(a,v)
        pair = a if sign == 1 else c
        eq(face+" path mean",m4,(a-c)*(2+sign*v))
        eq(face+" path second",e4,(1-a*c)*(1+(1+sign*v)**2)+(1-pair**2)*v*v)
        eq(face+" path entropy",s4,2*(c-a))
        m4,e4,s4 = approach(0,0)
        eq(face+" limiting mean",m4,-2*c)
        eq(face+" limiting second",e4,2)
        eq(face+" limiting entropy",s4,2*c)
        eq(face+" limiting relative variance",4*e4*c*c,2*m4*m4)
    return identities


def direct_logs(rec):
    q = list(map(F, rec["q"]))
    f = [1/(1+x) for x in q]
    lower_entropy = upper = F(0)
    for i,j in ((0,1),(1,2),(2,0)):
        t = abs(q[i]-q[j])/(q[i]+q[j])
        tl, tu = atanh_bounds(t, 48)
        upper += abs(f[j]-f[i])*tu
        lower_entropy += abs(f[j]-f[i])*tl
    v = F(rec["pivot"])
    lower = v*atanh_bounds(v, 48)[0]
    assert upper < F(2469, 2500) < lower and F(rec["Pi"]) > v*v
    a = F(83,100)
    assert a*atanh_bounds(a,48)[1] < lower_entropy
    return {"terms":48, "separator":"2469/2500", "lower_pivot":"83/100", "checked":True}


def figure_data(contrast):
    """Certify the fair samples and the integer staircase in the figure.

    With R = variance / mean^2 and t = tanh(g(S)), the floor is
    B(S) = 2/t^2 - 1. The upper endpoint test in floor_between proves
    B(S) < R - surplus without solving the scalar equation numerically.
    The same cycle coefficients checked by rings() give k donors in
    either direction, hence normalized variance (k/4)/(k/2)^2.
    """
    fair = []
    surplus = F(1, 12)
    for k in (4, 5, 6, 8, 10, 12, 14, 16):
        q = (2, 4, 2**k)
        eps = (3, 2, 1)
        row, _, bounds = law(q, eps)
        qmin = min(row["q"])
        assert surplus == (qmin-1)**2/(6*qmin)
        factor = sum(a*j for a, j in zip(row["S_coefficients"], (1, 2, k)))
        joint_lo, joint_hi = (factor*x for x in log_interval(F(2)))
        assert bounds[0] <= joint_lo <= joint_hi <= bounds[1]
        assert row["mean"] < 0
        floor_between(bounds, F(10001, 10000), row["R"] - surplus)
        row.update(S_log2_factor=factor, side="above")
        # Independently compute the moments from the Bernoulli occupations.
        basic, _, lo, hi = physical(q, eps, HALF)
        assert lo <= bounds[1] and bounds[0] <= hi
        for key in ("mean", "second", "variance", "R", "S_coefficients"):
            assert basic[key] == encode(row[key])
        fair.append(row)
    assert encode(fair[0]) == contrast["biases"]["1/2"]
    lengths = list(range(2, 9))
    staircase = []
    for n in lengths:
        k = n//2
        level = F(k, 4)/F(k, 2)**2
        assert level == F(1, k)
        staircase.append(level)
    return encode(dict(fair=fair, surplus=surplus, lengths=lengths, staircase=staircase))


def verify():
    P0 = verify_sparse()
    blocks = {e[:3] for e in P0}
    special = [a for a in sorted(blocks) if P0.get(a+(1,), 0) < 0]
    assert len(blocks) == 539 and len(special) == 30
    for a in ((2,4,0),(2,0,4)):
        assert all(P0.get(a+(i,), 0) >= 0 for i in range(4))
    values = verify_witnesses()
    contrast = verify_contrasts()
    strength = verify_strength()
    for target, independent in (("channel", contrast["channel"]), ("n4", contrast["n4"]),
                                ("n5_plus", contrast["padded"]),
                                ("biased", contrast["biases"]["9/10"]),
                                ("biased_3_4", contrast["biases"]["3/4"]),
                                ("forward", contrast["biases"]["1"])):
        for field in values[target].keys() & independent.keys():
            assert values[target][field] == independent[field], (target, field)
    a = F(13,25)
    b = contrast["biases"]["0"]
    assert 2*F(b["mean"])**2 < a*a*F(b["second"])
    assert a*atanh_bounds(a,48)[1] < F(b["S_log2_factor"])*log_bounds(2)[0]
    assert strength["newton"]["original"]["terms"] == len(P0)
    result = {"figure": figure_data(contrast), "strengthened": strength, "contrasts": contrast,
              "source": {"arxiv": "2612.04346v1", "sha256": SOURCE},
              "identities":polynomials(), "witnesses":values,
              "sparse":{"terms":len(P0),"blocks":len(blocks),"amgm":len(special),
                        "positive_coefficient":3072,
                        "exceptional_cubics":[[list(e),[P0.get(e+(i,),0) for i in range(4)]]
                                              for e in special]},
              "channel_direct":direct_logs(values["channel"]),
              "log_terms":14, "log_2_upper":"7/10",
              "biased_interpolation":{"mean":[-104,-2,255],"second":[108,-42,85],
                                      "entropy":[174,-32,255]},
              "saturation":{"sorted_faces":["0,0,2g","0,2g,2g"],
                            "fixed_S_limit":"2/tanh(g)^2-1","angle_error":"1-C/Q"},
              "status":"PASS"}
    for name in ("forward","biased","biased_3_4"):
        r = values[name]
        for field, poly in (("mean","mean"),("second","second"),("S_log2_factor","entropy")):
            a,b,d = result["biased_interpolation"][poly]
            assert F(r[field]) == (a+b*F(r["theta"]))/d
    (ROOT/"verification_report.json").write_bytes(
        (json.dumps(result, indent=2, sort_keys=True, ensure_ascii=True)+"\n").encode("ascii"))
    print("PASS.", len(result["identities"]), "+",len(strength["identities"]),
          "symbolic identities, rational path and log checks, Gram and cycle bounds, figure data.")


if __name__ == "__main__":
    verify()
