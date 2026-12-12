"""Laurent continued fractions. Binary integers encode F_2[T] low bit first."""

def binary_divmod(a, b):
    assert b
    q = 0
    while (shift := a.bit_length() - b.bit_length()) >= 0:
        a ^= b << shift
        q |= 1 << shift
    return q, a

def translate(a):
    """Substitute T+1 by the binary-digit form of Pascal's triangle."""
    length = 1 << max(0,(a.bit_length()-1).bit_length())
    i = 1
    while i < length:
        mask = ((1 << length)-1)//((1 << i)+1)
        a ^= (a >> i) & mask
        i *= 2
    return a

def long_output(P):
    """Input has zero constant term in v. Return P(v)^4/v in T=v+1."""
    assert P >= 2 and P % 2 == 0
    return translate(sum(1 << (4*i-1) for i in range(1,P.bit_length()) if (P>>i)&1))

def bits(w, vals):
    return int(w.translate(bytes.maketrans(bytes((1,2,3,4)), vals)),2)

def binary_cf(w,N):
    a = 1 << len(w)
    b = bits(w,b'1010')
    n = 0
    while n < N:
        q,b1 = binary_divmod(a,b)
        d = q.bit_length()-1
        assert d > 0 and 2*(n+d) <= len(w)
        yield n,d,q
        n += d
        a,b = b,b1

def grammar(w):
    # All parameter arithmetic uses the variable v=T+1, outputs use T.
    L,S,Q = 2,5,7
    a = translate(bits(w,b'1101'))  # H = J + indicator 3
    b = translate(bits(w,b'1011'))  # g = J + indicator 2
    yield L
    while a.bit_length() == b.bit_length():
        yield S
        a,b = (a^b)<<1,a
    yield L
    k,t = binary_divmod(b,a)
    P = k & ~1
    yield long_output(P)
    a,b = t ^ ((1^(k&1))*a),a
    while True:
        e,a = binary_divmod(a,b)
        assert e <= 1
        yield L if e else Q
        while True:
            k,t = binary_divmod(b,a<<1)
            assert k
            if k != 1:
                break
            yield S
            a,b = t,a<<1
        yield Q if e else L
        yield long_output(k & ~1)
        a,b = t ^ ((1^e^(k&1))*(a<<1)),a<<1

def odd_cf(w,N,p):
    """Polynomial long division on T^M and the reversed moment prefix."""
    import numpy as np
    a = np.zeros(len(w)+1, dtype=np.int16)
    a[0] = 1
    b = (np.frombuffer(w, dtype=np.uint8) % p).astype(np.int16)
    n = 0
    while n < N:
        assert a[0] and b[0]
        d = len(a)-len(b)
        assert d>0 and 2*(n+d)<=len(w) and (d+2)*p*p<32768
        yield n,d
        n += d
        inv = pow(int(b[0]),-1,p)
        for j in range(d+1):
            k = int(a[j])*inv%p
            if k:
                a[j:j+len(b)] -= k*b
        a %= p
        j = d+1
        while not a[j]:
            j += 1
        a,b = b,a[j:]


def first_failure(w,weights,p):
    """Jacobi inversion for a relabeled word, stopping at the first failure."""
    f = [weights[x-1] for x in w]
    g = [1]+[0]*(len(w)-1)
    for n in range(1,len(w)//2+1):
        if not f[0]:
            return n
        inv = pow(f[0],-1,p)
        a = (inv*g[0])%p
        b = ((g[1]-a*f[1])*inv)%p
        f,g = ([(t-a*x-b*y)%p for t,x,y in zip(g[2:],f[2:],f[1:])],f[:-2])
    raise ValueError('insufficient moments')
