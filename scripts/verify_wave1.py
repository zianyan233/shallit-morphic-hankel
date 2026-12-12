"""Independent exact computations for the Shallit Hankel branch. Python 3.10+."""
import csv
import io
import os
from pathlib import Path
import re
import sys
from collections import Counter
from math import isqrt

LIMIT = 552
CERT_LIMIT = 512
PRIMES = (2, 3, 5, 7, 11)
ROOT = Path(__file__).resolve().parent


def word(length):
    """Substitute entire words, then independently read binary digits."""
    x = "1"
    table = dict(zip("1234", ("12", "23", "14", "32")))
    while len(x) < length:
        x = "".join(table[c] for c in x)
    w = list(map(int, x[:length]))
    for i, value in enumerate(w):
        state = 1
        for digit in bin(i)[2:]:
            state = ((1, 2, 1, 3) if digit == '0' else (2, 3, 4, 2))[state - 1]
        assert value == state
    return w


def divide(a, b):
    assert b
    q, r = divmod(a, b)
    assert r == 0
    return q


def condensation(w):
    """Desnanot-Jacobi on every shifted minor inside the supplied prefix."""
    prev, row = [1] * (len(w) + 2), w
    output = [prev]
    count = 0
    while row:
        assert all(row)
        output.append(row)
        count += len(row)
        nxt = [divide(row[i] * row[i + 2] - row[i + 1] ** 2, prev[i + 2])
               for i in range(len(row) - 2)]
        prev, row = row, nxt
    return output, count


def jacobi(w):
    """Fraction-free three-term recurrence. Also retain polynomial coefficients."""
    # u[j] = L(X^(k+j) P_k), P_k has leading coefficient h_k.
    prev, u = [0] * (len(w) + 2), w
    prev_poly, poly = [], [1]
    h, g = 1, 0
    values, polys = [1], []
    while u:
        H = u[0]
        assert H and poly[-1] == h
        values.append(H)
        polys.append(poly)
        if len(u) < 3:
            break
        G = u[1]

        def combine(x, y, z):
            return divide(H*h*x + (H*g - h*G)*y - H*H*z, h*h)

        new = [combine(u[j], u[j-1], prev[j]) for j in range(2, len(u))]
        new_poly = [combine(x, y, z) for x, y, z in
                    zip([0]+poly, poly+[0], prev_poly+[0, 0], strict=True)]
        prev_poly, poly = poly, new_poly
        h, g, prev, u = H, G, u, new
    return values, polys


def mod4_det(w, n):
    """Gaussian elimination in Z/4, using two bit planes per row.

    If a whole pivot column is even, take out one factor of 2, represented
    in the running determinant. Two such extractions force determinant 0.
    """
    lo = sum((x & 1) << i for i, x in enumerate(w))
    hi = sum(((x >> 1) & 1) << i for i, x in enumerate(w))
    # Bits beyond column n-1 can be left in place as they never interact.
    rows = [(lo >> i, hi >> i) for i in range(n)]
    det = 1
    for k in range(n):
        bit = 1 << k
        i = next((i for i in range(k, n) if rows[i][0] & bit), None)
        if i is None:
            det = (2 * det) % 4
            if not det:
                return 0
            for j in range(k, n):
                a, b = rows[j]
                rows[j] = (a | (b & bit), b & ~bit)
            i = next((j for j in range(k, n) if rows[j][0] & bit), None)
            if i is None:
                return 0
        if i != k:
            rows[i], rows[k] = rows[k], rows[i]
            det = -det
        a, b = rows[k]
        if b & bit:  # pivot 3 = -1
            det = -det
            b ^= a
        # Add minus the current entry times the normalized pivot row.
        multiples = ((0, 0), (a, a ^ b), (0, a), (a, b))
        for j in range(k + 1, n):
            x, y = rows[j]
            entry = int(bool(x & bit)) + 2 * int(bool(y & bit))
            r, s = multiples[entry]
            rows[j] = (x ^ r, y ^ s ^ (x & r))
    return det % 4


def check_mod4(w, values):
    # Small independent unit tests including singular and even-pivot cases.
    for a in range(4):
        for b in range(4):
            for c in range(4):
                assert mod4_det([a, b, c], 2) == (a*c-b*b) % 4
    E = w[::2]
    D = [b-a+2 for a, b in zip(E, E[1:])]
    size = (len(values)-1 + 1)//2
    A, B, C, T = [[mod4_det(seq, k) for k in range(size+1)]
                  for seq in (E, [x-1 for x in E], D, [x-1 for x in D])]
    for n, v in enumerate(values):
        k, m = (n+1)//2, n//2
        assert (A[k]*T[m] + B[k]*C[m] - B[k]*T[m]) % 4 == v % 4


def check_gaps(w, values, polys):
    odds = [i for i, h in enumerate(values) if h % 2]
    gaps = Counter()
    for d, e in zip(odds, odds[1:]):
        gaps[e-d] += 1
        c = [x % 2 for x in polys[d]]
        assert c[-1]
        for j in range(e):
            assert sum(x*y for x, y in zip(c, w[j:j+d+1])) % 2 == (j == e-1)
        if e-d >= 3:
            assert d % 2 == 0 and (e-d) % 4 == 3
            assert not any(c[1::2]) and sum(c) % 2 == 0
    return dict(sorted(gaps.items()))


def check_scales(w, table):
    """All admissible shifts for each complete scale inside the triangle."""
    for p in (0, *PRIMES, 251):
        q = 1
        while 3*q+1 < len(table):
            assert w[q:2*q] == w[2*q:3*q] and abs(w[2*q]-w[3*q]) == 1
            for shift in range(q+1):
                normal = [n for n in range(3*q + 2 - shift)
                          if (table[n][shift] % p if p else table[n][shift])]
                assert any(n > q for n in normal)
                if q >= 2 and shift <= q//2:
                    assert any(q < n and n+shift <= 5*(q//2) for n in normal)
                for d, m in zip(normal, normal[1:]):
                    if d > q:
                        break
                    assert m+d+shift <= 3*q+1
            q *= 2


def mod_det(w, n, p):
    """Small auxiliary determinant by ordinary elimination over the prime field."""
    M = [list(w[i:i+n]) for i in range(n)]
    det = 1
    for k in range(n):
        j = next((j for j in range(k, n) if M[j][k] % p), None)
        if j is None:
            return 0
        if j != k:
            M[k], M[j] = M[j], M[k]
            det = -det
        pivot = M[k][k] % p
        det = det * pivot % p
        for i in range(k+1, n):
            v = M[i][k] * pow(pivot, -1, p) % p
            for l in range(k, n):
                M[i][l] = (M[i][l] - v * M[k][l]) % p
    return det


def check_lifts(w, h, polys):
    for p in PRIMES:
        good, unresolved = [], []
        normal = [i for i, x in enumerate(h) if x % p]
        for d, e in zip(normal, normal[1:]):
            if e == d+1:
                continue
            inv = pow(h[d], -1, p)
            c = [a*inv % p for a in polys[d]]
            assert c[-1] == 1
            # The full filtered prefix is needed up to twice the largest tested order.
            z = [sum(map(int.__mul__, c, w[i:i+d+1])) for i in range(2*e-d-1)]
            assert not any(x % p for x in z[:e-1]) and z[e-1] % p
            y = [sum(map(int.__mul__, c, z[i:i+d+1])) for i in range(len(z)-d)]
            for n in range(d+1, e):
                r = min(n-d, e-n)
                t = n-d-r
                assert d+2*r+t <= e
                a = [divide(x,p) for x in y[:2*r-1]]
                b = y[2*r:]
                lo = mod_det(a, r, p)
                hi = mod_det(b, t, p)
                assert hi  # matrix has nonzero anti-diagonal if t>0
                residue = h[d] * lo * hi % p
                assert divide(h[n], p**r) % p == residue
                (good if residue else unresolved).append(n)
        print(f'p={p} complete gaps through order {normal[-1]}, '
              f'exact first lift = {len(good)}, additional divisibility = {len(unresolved)}')
        if p == 2:
            assert 34 in normal and 35 in unresolved
            assert valuation(h[35],2) == 5


def valuation(x, p):
    assert x
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def check_lean_data(w, h):
    """Reconstruct the two packed coefficient strings without using the Lean proof."""
    p = 251
    n = CERT_LIMIT
    u = w[:2*n]
    v = [0] * len(u)
    A = B = 0
    running = 1
    for k in range(n):
        assert u[k] and all(x == 0 for x in u[:k])
        running = running * u[k] % p
        assert running == h[k+1] % p
        if k+1 == n:
            break
        y = -u[k] * pow(v[k-1], -1, p) % p if k else 0
        x = -(u[k+1]+y*v[k]) * pow(u[k], -1, p) % p
        A += x << (8*k)
        B += y << (8*k)
        v, u = u, [(a+x*b+y*c) % p for a, b, c in zip(u[1:], u, v)]
    src = (ROOT/'Hankel.lean').read_text()
    for name, expected in [('A', A), ('B', B)]:
        packed = re.findall(rf'^def {name} : ℕ := (\d+)$', src, re.M)
        assert packed == [str(expected)]
    assert not re.search(r'\b(sorry|native_decide|axiom|admit)\b', src)


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions.')
    assert os.environ.get('OMP_NUM_THREADS') == os.environ.get('OPENBLAS_NUM_THREADS') == '1'
    w = word(2*LIMIT)
    h, polys = jacobi(w)
    table, count = condensation(w)
    second = [row[0] for row in table]
    assert len(h) == LIMIT+1 and h == second and all(h)
    assert count == LIMIT*(LIMIT+1)
    print(f'Exact agreement through n={LIMIT}. Nonzero shifted minors in prefix length {len(w)} = {count}.')
    check_scales(w, table)
    check_lifts(w, h, polys)
    check_lean_data(w, h)
    check_mod4(w, h)
    print(f'Four half-size determinants agree mod 4 at all {len(h)} orders including zero.')
    print('Complete consecutive odd-order gaps and counts', check_gaps(w, h, polys))
    print('v2 distribution through 512', dict(sorted(Counter(valuation(x,2) for x in h[1:513]).items())))
    for p in PRIMES:
        vals = [valuation(x,p) for x in h[1:513]]
        zeros = [i+1 for i,x in enumerate(vals) if x]
        print(f'p={p}, first divisor at {zeros[0]}, divisible through 512 = {len(zeros)}, max valuation = {max(vals)}')
    primes = [p for p in range(2,252) if all(p % k for k in range(2,isqrt(p)+1))]
    assert [p for p in primes if all(x % p for x in h[1:513])] == [251]
    assert [i for i,x in enumerate(h) if x%251 == 0] == [552]
    assert valuation(h[552],251) == 1
    print('Smallest working prime through 512 is 251. First failure at order 552, v251 = 1.')
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator='\n')
    out.writerow(['n','h']+[f'mod{p}' for p in PRIMES]+[f'v{p}' for p in PRIMES]+['mod251'])
    for i,x in enumerate(h):
        out.writerow([i,x]+[x%p for p in PRIMES]+[valuation(x,p) for p in PRIMES]+[x%251])
    dest = ROOT/'values.csv'
    if sys.argv[1:] == ['--write']:
        dest.write_text(buf.getvalue())
    else:
        assert sys.argv[1:] == []
    assert buf.getvalue() == dest.read_text()
    print('Integer table and Lean certificate data verified.')


if __name__ == '__main__':
    main()
