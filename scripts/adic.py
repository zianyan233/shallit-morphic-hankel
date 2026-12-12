"""Fixed-precision p-adic Hankel contractions at unit leading minors."""
from math import gcd


def word(size):
    a = bytes([1])
    left = bytes.maketrans(bytes([1, 2, 3, 4]), bytes([1, 2, 1, 3]))
    right = bytes.maketrans(bytes([1, 2, 3, 4]), bytes([2, 3, 4, 2]))
    while len(a) < size:
        b = bytearray(2 * len(a))
        b[::2], b[1::2] = a.translate(left), a.translate(right)
        a = bytes(b)
    return a[:size]


def solve(s, d, m):
    """Return the reversed monic polynomial and reversed dual, padded at 0."""
    rows = [s[i:i+d] + [-s[i+d] % m, int(i == d-1)] for i in range(d)]
    # s[0:d-1] vanishes modulo p, so reversing the rows gives unit pivots.
    rows.reverse()
    for i, v in enumerate(rows):
        u = pow(v[i], -1, m)
        v[:] = [x * u % m for x in v]
        for j, w in enumerate(rows):
            if i != j and (b := w[i]):
                w[:] = [(x - b*y) % m for x, y in zip(w, v)]
    return [1] + [v[d] for v in reversed(rows)], [0] + [v[d+1] for v in reversed(rows)]


def vdet(s, d, p, m):
    """Eliminate a least-valuation entry. Reject insufficient precision."""
    a = [s[i:i+d] for i in range(d)]
    v = 0
    while a:
        g, i, j = min((gcd(x, m), i, j)
                      for i, row in enumerate(a) for j, x in enumerate(row))
        if g == m:
            raise ArithmeticError("increase p-adic precision")
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        b = a[0]
        inv = pow(b[0] // g, -1, m // g)
        # The multiplier is determined modulo m/g and g divides the pivot row.
        a = [[(x - (row[0] // g)*inv*y) % m for x, y in zip(row[1:], b[1:])]
             for row in a[1:]]
        while g > 1:
            v += 1
            g //= p
    if p**v >= m:
        raise ArithmeticError("determinant is zero at this precision")
    return v


def values(N, p, precision):
    """Contract the leading unit block of f/g. See README for the formula."""
    import numpy as np

    m = p**precision
    wrap = m == 2**64
    assert wrap or m*m <= 2**64
    # Allow 128 extra moments on each side to finish the last block.
    length = 2*(N+128)
    f = np.frombuffer(word(length), dtype=np.uint8).astype(np.uint64)
    g = np.zeros(length, dtype=np.uint64)
    g[0] = 1
    ans = [0]
    blocks = []
    while len(ans) <= N:
        d = 1
        while d <= 128 and int(f[d-1]) % p == 0:
            d += 1
        assert d <= 128
        blocks.append(d)
        s = []
        assert g[0] == 1
        for i in range(2*d):
            s.append((int(f[i]) - sum(s[j]*int(g[i-j]) for j in range(i))) % m)
        for j in range(1, d):
            ans.append(vdet(s, j, p, m))
        ans.append(0)
        if len(ans) > N:
            break
        a, c = solve(s, d, m)
        length -= 2*d

        def combine(q, k):
            # Extract (q*f - [q*s]_{<d}*g)/X^k.
            b = [-sum(q[j]*s[i-j] for j in range(i+1)) % m for i in range(d)]
            y = np.zeros(length, dtype=np.uint64)
            for seq, poly in ((f, q), (g, b)):
                for i, u in enumerate(poly):
                    if u:
                        y += np.uint64(u)*seq[k-i:k-i+length]
                        if not wrap:
                            y %= np.uint64(m)
            return y
        f, g = combine(a, 2*d), combine(c, 2*d-1)
    return ans[:N+1], blocks
