#!/usr/bin/env python3
"""Exact finite checks for the Class 10 permutation note. Python 3.9+, stdlib.

    python3 class10_verify.py              # ~10-25 s on a laptop
    python3 class10_verify.py --quick      # smaller moment table
    python3 class10_verify.py --csv points.csv

All recurrences and all checks of the parity constant use integer arithmetic.
Floats only format tables, compute W and normal approximations, and export
a plot. The finite checks do not constitute a proof of the limit theorems.
"""
import argparse
import csv
import itertools
import math
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction

def terms(n):
    """Yield j=n-1-2i and C(n-i-1,i), in increasing i."""
    c = 1
    for i in range((n+1)//2):
        j = n - 2*i - 1
        yield j, c
        if j >= 2:
            c = c*j*(j-1) // ((i+1)*(n-i-1))

def counts(N):
    """Counts of all, first ascent, sum D, sum D^2."""
    rows = [(1, 0, 0, 0)]
    for n in range(1, N+1):
        a = b = int(n % 2 == 0)
        u = v = 0
        for j, c in terms(n):
            x, y, h, k = rows[j]
            a += c*x
            b += c*y
            u += c*(h+x)
            v += c*(k+2*h+x)
        rows.append((a, b, u, v))
    return rows

def laws(N):
    """Coefficient vectors for D in all and first-ascent subfamilies."""
    A, B = [[1]], [[0]]
    for n in range(1, N+1):
        a, b = [0]*(n+1), [0]*(n+1)
        a[0] = b[0] = int(n % 2 == 0)
        for j, c in terms(n):
            x, y = A[j], B[j]
            for d in range(j % 2, j+1, 2):
                a[d+1] += c*x[d]
                b[d+1] += c*y[d]
        A.append(a)
        B.append(b)
    return A, B

def triples(A, B, n):
    """Exact histogram of T=#321, split by first and last comparisons."""
    assert n >= 2
    out = [0]*(n-1)
    for d in range(n % 2, n+1, 2):
        down = A[n-1][d-1] if d else 0
        up_down = B[n-1][d-1] if d else 0
        up_up = B[n][d] - up_down
        down_up = A[n][d] - down - up_up
        for k, c in [(d, up_up), (d-1, down_up+up_down), (d-2, down-up_down)]:
            assert c >= 0
            if c:
                assert 0 <= k <= n-2
                out[k] += c
    assert sum(out) == sum(A[n])
    return out

def exhaustive(n):
    """Independent definition-level enumeration, not using the block rule."""
    D, F, T = Counter(), Counter(), Counter()
    for p in itertools.permutations(range(n)):
        triples_ = list(zip(p, p[1:], p[2:]))
        if any(a < b < c or a < c < b or b < c < a
               for a,b,c in triples_):
            continue
        d = n - 2*sum(a < b for a,b in zip(p, p[1:]))
        D[d] += 1
        if n >= 2 and p[0] < p[1]:
            F[d] += 1
        T[sum(a > b > c for a,b,c in triples_)] += 1
    return D, F, T

def check_small(A, B, upto=9):
    for n in range(upto+1):
        D, F, T = exhaustive(n)
        assert A[n] == [D[j] for j in range(n+1)]
        assert B[n] == [F[j] for j in range(n+1)]
        if n >= 2:
            assert triples(A, B, n) == [T[j] for j in range(n-1)]
    print("Definition-level check passed through n =", upto)

def check_by_ranks(A, B, upto=36):
    """Independent DP by appending the rank of the next letter.

    Key = (last two ranks, first comparison, number of 321 windows).
    Appending rank z shifts each of the two old ranks >= z up by one.
    This test does not use a terminal-block decomposition.
    """
    states = {(1,2,True,0): 1, (2,1,False,0): 1}
    for n in range(2, upto+1):
        hist = [0]*(n-1)
        all_d, first_d = [0]*(n+1), [0]*(n+1)
        following = Counter()
        for (x, y, first, t), count in states.items():
            hist[t] += count
            d = t + 2 - first - (x < y)
            all_d[d] += count
            if first:
                first_d[d] += count
            if n == upto:
                continue
            for z in range(1, n+2):
                i, j = x+(x>=z), y+(y>=z)
                if i > j > z or j < i < z or z < i < j:
                    following[j, z, first, t+(i>j>z)] += count
        assert all_d == A[n] and first_d == B[n] and hist == triples(A,B,n)
        states = following
    print("Independent rank-insertion check passed through n =", upto)

def certificate(rows):
    """The note bounds total escape mass past this window by 10^-47."""
    assert len(rows) >= 512
    for n in range(1,512):
        assert all(c == math.comb(n-i-1,i) for i, (j,c) in enumerate(terms(n)))
    ratios = [Fraction(b,a) for a,b,_,_ in rows[256:512]]
    lo, hi = min(ratios), max(ratios)
    eps = Fraction(1, 10**47)
    # Sum_{m>=512} 2^(9-m/3) < 5*2^(9-170) < 10^-47.
    assert Fraction(5, 2**161) < eps
    q = 35879650952783578766
    assert Fraction(q, 10**20)+eps < lo <= hi < Fraction(q+1, 10**20)-eps
    with localcontext() as ctx:
        ctx.prec = 36
        for name,x in [("min",lo), ("max",hi), ("width",hi-lo)]:
            print(name, Decimal(x.numerator)/Decimal(x.denominator))
    print("Proved interval (with tail bound from the note):",
          "0.35879650952783578766 < theta < 0.35879650952783578767")
    return float(lo)

def scales(n):
    L = math.log(2*n)
    w = L
    for _ in range(10):
        w -= (w + math.log(w) - L)*w/(1+w)
    mu, var = n/w, 2*n/(w*(1+w))
    logG = n*((w-1)/2 + 1/(2*w)) - w*w/16 - w/4 - math.log1p(w)/2
    return w, mu, var, logG

def table(rows):
    print("   n       E[D]         n/w       Var[D]      sigma^2       a_n/G_n")
    for n in [50,100,200,400,500,1000,1999,2000]:
        if n >= len(rows):
            continue
        a,b,m,v = rows[n]
        w,mu,var,g = scales(n)
        print(f"{n:4d} {m/a:12.6f} {mu:11.6f} {(a*v-m*m)/(a*a):12.6f}"
              f" {var:12.6f} {math.exp(math.log(a)-g):13.9f}")

def point_rows(A, B, n, theta):
    a = sum(A[n])
    t = triples(A,B,n)
    _,mu,var,_ = scales(n)
    for k,c in enumerate(t):
        phi = math.exp(-(k-mu)**2/(2*var))/math.sqrt(2*math.pi*var)
        yield (k, c/a, 2*theta*phi, 2*(1-theta)*phi)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--csv", help="export the n=400 triple-count distribution")
    args = ap.parse_args()
    A,B = laws(400)
    check_small(A,B)
    check_by_ranks(A,B)
    rows = counts(511 if args.quick else 2000)
    for n,(a,b) in enumerate(zip(A,B)):
        assert (sum(a),sum(b),sum(i*c for i,c in enumerate(a)),
                sum(i*i*c for i,c in enumerate(a))) == rows[n]
    print("Full distributions agree with count and moment recursion through n=400.")
    theta = certificate(rows)
    table(rows)
    data = list(point_rows(A,B,400,theta))
    for j in range(76,83):
        k,p,s,o = data[j]
        print(f"k={k:2d}   exact P(T=k)={p:.8f}   asymptotic={(o if k%2 else s):.8f}")
    if args.csv:
        with open(args.csv, "w", newline="", encoding="utf-8") as f:
            wr = csv.writer(f)
            wr.writerow(["k","exact","same_parity_curve","opposite_parity_curve"])
            wr.writerows(data)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that exact checks are enabled.")
    main()
