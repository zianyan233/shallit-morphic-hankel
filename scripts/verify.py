"""Regenerate or check the Wave 2 data, without rerunning the earlier range tests."""
import argparse
import csv
import io
import itertools
from collections import Counter
from pathlib import Path

import sympy as sp
from adic import values, word
from fraction import binary_cf, grammar, odd_cf, first_failure

N = 8192
HERE = Path(__file__).resolve().parent
PRIMES = (2,3,5,7,11)
PREC = {2:64,3:20,5:13}


def check_algebra(w):
    x, a, b, c = sp.symbols("x a b c")
    M = sp.Matrix([[1,0,1,0],[x,1,0,x],[0,x,0,1],[0,0,x,0]])
    assert M.det()==x**3-x
    row = sp.Matrix([[0,a,b,c]])
    R = sp.Matrix.vstack(row*M*M.subs(x,x**2), row*M.subs(x,x**2), row)
    difference = R[:,1:]-R[:,:1]*sp.ones(1,3)
    delta = sp.Poly(difference.det(),x)
    assert delta.nth(0) == -a*b**2
    assert delta.nth(1).subs(a,0)==-b**3
    assert delta.nth(2).subs(b,0)==a*c**2
    assert delta.nth(3).subs({b:0,c:0})==-a**3
    assert delta.nth(5).subs({a:0,b:0})==c**3

    # Scalar Mahler coefficients, by signed maximal minors.
    row = sp.Matrix([[1,2,3,4]])
    T = sp.Matrix.vstack(*(row*sp.prod(M.subs(x,x**(2**i)) for i in range(j,3))
                           for j in range(4)), sp.ones(1,4))
    cof = []
    for j in range(5):
        minor = T.copy()
        minor.row_del(j)
        cof.append(sp.Poly((-1)**j*minor.det(),x))
    assert all(sp.expand(q)==0 for q in sp.Matrix([[p.as_expr() for p in cof]])*T)
    assert cof[0].as_expr()==4-9*x**4-3*x**6+9*x**8-9*x**10
    for k in range(1024):
        total = 0
        for j,pol in enumerate(cof):
            for (r,),e in pol.terms():
                step = 2**min(j,3)
                if k>=r and (k-r)%step==0:
                    total += int(e)*(1 if j==4 else w[(k-r)//step])
        assert total==0
    print('Scalar Mahler equation verified in Z[x] and at 1024 coefficients.')
    return [p.as_expr() for p in cof]


def check_sections(w):
    M = len(w)
    U = [t&1 for t in w]
    def D(seq,k):
        return [seq[i//k] if i%k==0 else 0 for i in range(M)]
    u2,u4,u8 = (D(U,k) for k in (2,4,8))
    E = [u2[i]+(u4[i-2]-u8[i-2] if i>=2 else 0) for i in range(M)]
    for i,t in enumerate(w):
        assert t==((1,2,1,3),(2,3,4,2))[i%2][w[i//2]-1]
        assert U[i]==i%2+E[i]-(E[i-1] if i else 0)
        assert t==2+U[i]-2*u2[i]+(2*(u2[i-1]-u4[i-1]) if i else 0)
    print(f'Indicator system and projection agree on {M} coefficients.')


def kernel_info(seq,depth=6,rows=128,start=0):
    # Columns are binary sections evaluated on consecutive rows.
    # Use integer bit operations for Gaussian elimination over F_2.
    basis,distinct = {},set()
    for k in range(depth+1):
        for r in range(1<<k):
            v = sum((seq[(n<<k)+r]%2)<<n for n in range(start,start+rows))
            distinct.add(v)
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
    return len(distinct),len(basis)


def rank_obstruction():
    # Positive row labels avoid any convention about leading zeros.
    size = (1024+1)*512
    odd = bytearray(size)
    for i,_,_ in binary_cf(word(2*size+2048),size):
        odd[i] = 1
    j = 1
    for lower in range(1,N+1):
        j = max(lower,j)
        while not (odd[j] and odd[j+1]):
            j += 1
        assert j%2==1 and j+1<=7225*lower+3300
    print('Adjacent odd pair bound checked for all lower limits through',N)
    result = kernel_info(odd,9,1024,1)
    print('Binary sections of the parity sequence, distinct and rank',result)
    return result


def local_solution():
    # Construct G(T) at 0 from G=(1+T)^(-2)+(1+T)(G²+G⁴+T⁴G⁸).
    g = [1]
    def term(i):
        if i<0:
            return 0
        return ((g[i//2] if i%2==0 else 0)
                ^ (g[i//4] if i%4==0 else 0)
                ^ (g[(i-4)//8] if i%8==4 else 0))
    for i in range(1,1024):
        g.append((1-i%2)^term(i)^term(i-1))
    # Independently substitute into the cleared polynomial at T=0.
    z = sum(bit<<i for i,bit in enumerate(g))
    def square(z):
        return sum(1<<(i*2) for i in range(1024) if z>>i&1)
    z2 = square(z)
    z4 = square(z2)
    w = z2^z4^(square(z4)<<4)
    assert (z^(z<<2)^1^w^(w<<1)^(w<<2)^(w<<3)) % (1<<1024) == 0
    print('Local root verified at T=0 to precision 1024.')


def check_recodings(w):
    for p in PRIMES:
        m,t = max((first_failure(w[:256],(1,)+t,p),t)
                  for t in itertools.product(range(p),repeat=3))
        assert m=={2:2,3:8,5:21,7:53,11:82}[p]
        print('p',p,'latest first failure',m,'witness',(1,)+t)


def tables(w):
    v = {}
    degrees = {}
    qs = {}
    total = 0
    for p in PRIMES:
        ds = {}
        if p==2:
            g = grammar(w)
            for n,d,q in binary_cf(w,N):
                assert next(g)==q
                ds[n] = d
                qs[n] = format(q,'b')
        else:
            ds = dict(odd_cf(w,N,p))
        degrees[p] = ds
        print('F',p,'degree histogram',sorted(Counter(ds.values()).items()))
        if p not in PREC:
            continue
        a,blocks = values(N,p,PREC[p])
        assert max(a)<PREC[p] and list(ds.values())==blocks
        assert [n for n in range(N) if a[n]==0]==list(ds)
        v[p] = a
        assert kernel_info(a)==(127,126 if p==3 else 127)
        assert (max(a),a.index(max(a)))=={2:(22,2124),3:(9,534),5:(6,4927)}[p]
        print(f'v_{p} maximum {max(a)} at {a.index(max(a))}, '
              f'binary sections and rank {kernel_info(a)}')
        print(f'normal indicator mod {p}, sections and rank '
              f'{kernel_info([int(x==0) for x in a])}')
    # Read existing exact data, do not invoke either Wave 1 experiment.
    with (HERE.parent/'w1_hankel'/'values.csv').open() as f:
        for row in csv.DictReader(f):
            n = int(row['n'])
            for p in PREC:
                assert v[p][n]==int(row[f'v{p}'])
            for p in PRIMES:
                assert (n in degrees[p])==(int(row[f'mod{p}'])!=0)
            total += 1
    assert total>=501
    print(f'Confirmed agreement with {total} stored Wave 1 rows.')
    for m in range(1,N//2):
        assert v[2][2*m] or v[2][2*m+1]
    print('Pairs checked', N//2-1)
    for p in PREC:
        n,d = max(degrees[p].items(),key=lambda t:t[1])
        print(f'p={p} maximal block starts at {n}, length {d}, valuations',v[p][n:n+d+1])
    assert [v[p][960] for p in PREC]==[10,2,2]
    print('First n with all three valuations >= 2:',
          next(n for n in range(N+1) if min(v[p][n] for p in PREC)>=2))
    out = io.StringIO()
    rows = csv.writer(out,lineterminator='\n')
    rows.writerow(['n','v2','v3','v5','degQ']+[f'deg{p}' for p in PRIMES]+['quotient2'])
    for n in range(N+1):
        rows.writerow([n]+[v[p][n] for p in PREC]+[1 if n<N else '']
                      +[degrees[p].get(n,'') for p in PRIMES]+[qs.get(n,'')])
    return out.getvalue()


def main():
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    w = word(2*(N+128))
    check_sections(w)
    local_solution()
    assert rank_obstruction()==(1023,1023)
    polynomials = check_algebra(w)
    check_recodings(w)
    table = tables(w)
    for j,P in enumerate(polynomials):
        print(f'C{j} = {P}')
    file = HERE/'profiles.csv'
    if args.write:
        file.write_text(table)
    assert file.read_text()==table
    print('All coefficient, continued-fraction and valuation checks passed.')


if __name__=='__main__':
    main()
