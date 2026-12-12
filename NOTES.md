# Shallit's morphism, Mahler equations and Hankel gaps

**Partial result.** I do not have a proof that every integer determinant is nonzero, or an index where it vanishes. The main new positive result is that **adjacent orders with both determinants odd occur at every scale**. The continued fraction modulo 2 gives an exact recurrence for these pairs. It also puts a strong restriction on possible parity proofs.

Write \(h_0=1\), \(h_n=\det(w_{i+j})_{0\le i,j<n}\), where \(w\) starts at 1 and the images are \(12,23,14,32\) in this order. This is the four-letter candidate in [Shallit and Shallit, §4](https://arxiv.org/pdf/2612.10148#page=8). Their construction of a zero-avoiding sequence uses a different alphabet and word.

* For \(m\ge1\), \(2\mid h_{2m}h_{2m+1}\). There are infinitely many \(m\) with \(h_{2m-1}h_{2m}\) odd. More precisely, for \(N\ge1\) there is such a pair starting at \(j=2m-1\) with \(N\le j<7225N+3300\). The constant is deliberately loose.
* The minimal inhomogeneous linear 2-Mahler order is three, even after any nonconstant letter recoding over any field. In characteristic two the original generating series has degree eight. Over \(\mathbb Q\) and modulo every odd prime it is transcendental.
* No nonconstant rational letter recoding admits a fractional-linear equation with any one of its dyadic iterates. Over \(\mathbb F_2\), **every** rational expression in the indicator series and the variable has infinitely many singular Hankel orders after taking its proper Laurent part.
* A general Schur complement identity works over prime powers, including across gaps in the normal orders modulo the prime. It gives exact valuations at 2, 3 and 5 through order 8192. A computation on binary sections gives a lower bound of 1023 on the dimension of a binary linear representation of the parity sequence.

## Reproduction and scope

Run `bash verify.sh` in this directory. It sets the requested thread counts, runs Python with NumPy and SymPy, invokes Lean through the specified Lake project, and checks all 24 axiom reports. It reads the adjacent Wave 1 CSV as a regression reference. It never runs the Wave 1 finite certificates.

| Claim | Verification in this branch |
|---|---|
| Indicator system, projection, scalar equation for \(U\), octic relation | Lean, plus coefficient checks |
| Finite independence bound for the indicators and nonzero determinant of the three recoding rows | Lean |
| At least one even determinant at orders \(2m,2m+1\) | Lean theorem `Parity.pairs` stated as a divisibility disjunction |
| Unit block contraction and residual convolution over any commutative ring | Lean |
| Initial series representation and rational identities in the continued-fraction algorithm | Lean, plus independent Euclidean comparison |
| Necessity of the binary perfect-complexity identity, local power series root and local impossibility | Lean |
| Irreducibility, field arguments, degree choices, infinitude and scale bound for adjacent pairs | Written proofs below. The complete deductions have not been formalized |
| Numerical tables, rank and exhaustive small-field recodings | Python, outside Lean |

The standalone source `Wave2.lean` uses the Wave 1 word definition and some of its parity-sum lemmas. It contains no finite nonvanishing certificate. The axiom reports contain only standard axioms.

## 1. Exact system and order

Use ordinary power series, \(D f=f(x^2)\), \(J=1/(1-x)\), \(I_j=\sum_{w_n=j}x^n\), \(U=I_1+I_3\), \(F=\sum w_nx^n\). The two exact digit rules are
\[
 w_{2n}=1+[w_n=2]+2[w_n=4],\qquad
 w_{2n+1}=2+[w_n=2]+2[w_n=3].
\]
Reading the two positions of each image gives
\[
 I=M(x) DI,\qquad
 M(x)=\begin{pmatrix}1&0&1&0\\x&1&0&x\\0&x&0&1\\0&0&x&0\end{pmatrix},
 \qquad \det M=x^3-x.
\]
In particular \(I_1=DU,\ I_3=U-DU,\ I_4=x(DU-D^2 U),\ I_2=J-U-I_4\). This yields
\[
 U=xDJ+(1-x)(DU+x^2D^2U-x^2D^3U),\qquad
 F=2J+U+2(x-1)DU-2xD^2U.
\]

Here is an exact scalar equation solely for \(F\), given by small determinants to avoid long coefficients. Set \(r=(1,2,3,4)\). Stack the rows
\[
 B_j=r\prod_{i=j}^2 M(x^{2^i})\quad (0\le j\le3),\qquad
 B_4=(1,1,1,1)
\]
in increasing order. Use the identity for the empty product. Put \(C_j=(-1)^j\det B_{\widehat j}\), deleting row \(j\). Then
\[
 \boxed{\sum_{j=0}^3 C_j(x)F(x^{2^j})+\frac{C_4(x)}{1-x^8}=0.}
\]
Indeed the signed cofactor row kills \(B\), which acts on \(I(x^8)\). For example \(C_0=4-9x^4-3x^6+9x^8-9x^{10}\). The verifier expands and prints every coefficient, checks the polynomial identity and tests 1024 terms.

**Independence.** For polynomials \(p_i\) of degree at most \(2^k\), vanishing of the first \(9\cdot2^k\) coefficients of \(\sum p_iI_i\) forces every \(p_i=0\). For \(k=0\) evaluate at indices \(0,1,2,3,4,6,7,8\). For the induction multiply the row of polynomials by \(M\), then take the even and odd coefficient sections separately. Each new row has degree at most \(2^{k-1}\). Both vanish by induction and the original row vanishes by injectivity of multiplication by \(M\). See `Mahler.independent`. This also implies independence of the four series at any common dyadic dilation over the rational function field, by taking sections.

For a recoding subtract its first value, leaving \((0,a,b,c)\). Multiplication by \(M(x)\), followed by subtracting the new first value, sends its differences to
\[
 R_x(a,b,c)=(a+x(b-a),x(c-a),b).
\]
Take the determinant with rows \(R_{x^2}R_x(a,b,c),R_{x^2}(a,b,c),(a,b,c)\), applying the inner map first. Its constant coefficient is \(-ab^2\). If it vanishes identically and \(b\ne0\), then \(a=0\) and the linear coefficient is \(-b^3\), impossible. For \(b=0\) the quadratic coefficient is \(ac^2\). If \(c=0\) the cubic coefficient is \(-a^3\), and if \(a=0\) the quintic coefficient is \(c^3\). This proves the determinant is nonzero for every nonconstant coding, as checked in `Recoding.full`. Together with independence this gives linear independence of \(1,F,DF,D^2F\) for each such coding. The cofactor argument gives order at most three.

Over any odd prime field the recoded word is 2-automatic. Algebraicity would make it \(p\)-automatic by Christol, hence eventually periodic by Cobham, contradicting independence. See [Adamczewski and Bell, pp. 2 and 4](https://www.math.uwaterloo.ca/~jpbell/ABK.pdf). Over the rationals clear the alphabet denominators and reduce a primitive polynomial relation modulo an odd prime preserving a nonconstant coding. This gives the same contradiction.

## 2. Degree eight and the failure of single-iterate transformations

Reduce modulo two. Now \(F=U\), \(Df=f^2\), and
\[
 x+(1+x)^2F+(1+x)^3(F^2+x^2F^4+x^2F^8)=0. \tag{1}
\]
For the valuation at \(x+1\), the coefficients at degrees \(0,1,2,4,8\) have valuations \(0,2,3,3,3\). This proves irreducibility directly. Assign a term \(a_iY^i\) the weight \(8\,\mathrm{ord}_{x+1}(a_i)-3i\). The smallest and largest indices of minimum weight both add under multiplication, since at each extreme the minimum contribution is unique. The two extremes for (1) are 0 and 8. In any factorization both factors must therefore attain their minimum at both endpoints. A factor of degree \(d\) would satisfy \(8\mid3d\). This argument also works over an algebraic closure of the constant field.

Every nonconstant binary letter series \(W\) is a rational constant plus a linearized expression in \(F,F^2,F^4\). The recoding determinant conversely expresses \(F\) using \(1,W,W^2,W^4\). Thus \(W\) has degree eight too.

Here is an obstruction to a hyperquadratic equation for **any** such \(W\). The conjugates of \(F\) form a translate of the three-dimensional binary space of solutions of
\[
 L(y)=y+(1+x)(y^2+x^2y^4+x^2y^8)=0.
\]
They are distinct because (1) is separable. The conjugates of \(W\) form a translate of an isomorphic binary space \(V\), by the two linearized expressions above.

Suppose \(W^{2^k}=(aW+b)/(cW+d)\) for \(k\ge1\) with rational coefficients. The transformation is invertible since the eight images are distinct. If \(c\ne0\), sum the four images on any affine plane of conjugates. The Frobenius sum is zero. On the fractional-linear side the constant cancels and the sum of the four reciprocals, after rescaling, is
\[
 \frac{uv(u+v)}{z(z+u)(z+v)(z+u+v)}
\]
for two independent differences \(u,v\). This is nonzero. Thus the map is affine, so all nonzero elements of \(V\) are constant multiples of each other, since their ratios satisfy \(r^{2^k}=r\).

Work over \(\overline{\mathbb F}_2((x))\). There is a unique unit solution of \(L(y)=0\), obtained recursively from constant term 1 since the linear term is \(y\). A solution of positive order is impossible. For negative integer order \(m\), the term of order \(2+8m\) would be the unique lowest term. Thus this Laurent field contains only two of the eight solutions. Yet the image of the unit solution in \(V\) is nonzero and lies in this field. The constant-ratio property would put all of \(V\), and hence all eight original differences by the inverse expression, in the field. This contradiction proves the claim.

Over \(\mathbb Q\), subtract the first letter value, clear denominators and divide out the common content of the differences. This affine change of generating series preserves the existence of a bilinear relation between \(W(x)\) and \(W(x^{2^k})\). Reduce a primitive such relation modulo 2. The normalized coding remains nonconstant. A degenerate bilinear equation would force one of the series to be rational, and an invertible one was just excluded.

## 3. An exact continued fraction modulo two

Use \(T=x^{-1}\), \(v=T+1\) and \(G=T^{-1}F(T^{-1})\). Every input letter sequence is converted to a strictly proper Laurent series with the same shift by one. For a proper series \(Y\), a step emits the polynomial part of \(1/Y\) and retains the fractional part. All signs here are binary.

The normal orders are exactly the cumulative degrees of the outputs, starting at zero. To see this, let \(p_i/q_i\) be consecutive convergents with denominator degrees \(d_i\). The degree of \(q_i G-p_i\) is \(-d_{i+1}\) by the continuant identity. This gives a nonzero kernel vector at every intermediate order by padding \(q_i\). For any polynomial of degree below \(d_i\), use the basis \(T^j q_s\) for \(s<i,\ 0\le j<d_{s+1}-d_s\). The leading negative degrees of the corresponding fractional parts are distinct and cover \(-1,\ldots,-d_i\). Thus no nonzero vector can be in the kernel at \(d_i\). This argument works over all the fields used here.

Let \(g\) correspond to the indicator of letters other than 2 and \(b\) to the indicator of letters other than 3. The word gives
\[
 G=v^{-2}+vg^2,\qquad g=vg^2+b^2,\qquad
 z=b/g,\qquad G=A(z)=\frac{v^3+v^2+z^4}{v^2(v^2+z^4)} .
\]
Use the following output polynomials and states
\[
 L=v+1,\quad S=v^2,\quad Q=v^2+v+1,\qquad
 B(z)=\frac{v^2+Qz^4}{v^3+v^2+z^4},\quad
 Y(z)=\frac{v+1+v^2 z^4}{v^3}.
\]
The operator \(\operatorname{pos}(u)\) keeps only the strictly positive powers of \(v\), excluding the constant.

1. Emit \(L\) at \(A(z)\), obtaining \(B(z)\). While \(z\) has degree zero, emit \(S\) and replace \(z\) by \(v(1+1/z)\), staying in \(B\). When \(z\) is proper, emit \(L\). The residual is \(v^3z^4/(v^2+Qz^4)\). Write \(1/z=P+t\) with \(P=\operatorname{pos}(1/z)\). Emit \(P^4/v\) and enter \(Y(1+t)\).
2. At \(Y(z)\), write \(z=e+r\) with \(e\in\{0,1\}\) and \(r\) strictly proper. Emit \(H=L\) if \(e=1\), and \(H=Q\) otherwise. The residual is
\[
 Z_H(r)=\frac{1+v^2Hr^4}{H+v^2+v^2r^4}.
\]
3. While \(r\) has degree \(-1\), emit \(S\) and replace \(r\) by \(1+1/(vr)\), staying in \(Z_H\). On exit emit \(H+v^2\), the other member of \(\{L,Q\}\). The residual is \(v^5r^4/(1+v^2Hr^4)\).
4. Write \(1/(vr)=P+t\) with \(P=\operatorname{pos}(1/(vr))\). Emit \(P^4/v\) and return to step 2 with \(z=1+e+t\).

The equalities are cross-multiplied in the Lean namespace `CF`. Each step gives a proper remainder, as follows from the indicated degree bounds. In the two loops the updated parameters have degrees at most 0 and at most \(-1\), respectively. The exit residuals have degree at most \(-3\). The parameters cannot become rational because the current proper residual would then be rational, contradicting the degree of \(G\). Neither loop can continue forever, since an infinite constant \(S\) tail satisfies \(y^2+Sy+1=0\), again contradicting degree eight.

Thus the initial outputs are \(L S^3 L v^3\) (the six steps use only a finite prefix). Every subsequent block is exactly one of
\[
 L S^k Q R,\qquad Q S^k L R,\qquad
 R=v^3 A_0(v)^4,\quad A_0\in\mathbb F_2[v]\setminus\{0\}.
\]
In particular each block gives an adjacent pair of odd determinants. Its starting order is odd, each \(L\) goes from odd to even, and each \(R\) goes from even to odd. No adjacent pair starts at a positive even order.

### Quantitative bound for an adjacent pair

Suppose a run of \(k\) outputs \(S\) begins at normal order \(d\ge1\). Write
\[
 G=\frac{p+p' y}{q+q' y}
\]
using the convergent of degree \(d\), its predecessor, and the proper tail \(y\) beginning with that run. The map \(t\mapsto1/(S+t)\) decreases the degree of a difference of proper Laurent series by 4. Comparing \(y\) to the infinite \(S\) tail gives \(\deg(y^2+Sy+1)\le1-4k\). Put
\[
 E(Z)=(p+qZ)^2+S(p+qZ)(p'+q'Z)+(p'+q'Z)^2 .
\]
Its linear coefficient is \(S\), and \(E(G)\ne0\) since \(G\) has degree eight. Since \(\deg(p'+q'G)=-d\), one gets \(\deg E(G)\le1-4k-2d\).

Now \(x^{2d+2}E(G)\) is a polynomial combination of the four indicators with multipliers of degree at most \(2d+4\). Indeed, \(G=xF(x)\), \(F^2=I_1\), and \(1=(1+x)\sum I_i\). Apply the finite independence bound at the smallest power of two at least \(2d+4\). It gives
\[
 4d+1+4k < 9\cdot 2^{\lceil\log_2(2d+4)\rceil}
 \le 18(2d+4),\qquad d+2k<17d+36.
\]

For any normal order \(d\ge1\) its successor is at most \(5d\). This is the unshifted [Wave 1 dyadic bound](../w1_hankel/README.md) with \(q\) the least power of two at least \(d\). Indeed the successor is at most \(3q+1-d\), and \(q\le2d-1\). Start at the first normal order \(d\ge N\), so \(d\le 5N\). Before reaching the next \(L\), the block rule allows at most a run of \(S\), a \(Q\), one \(R\), a \(Q\) and a run of \(S\), in that order with omissions. The starting order of that \(L\) therefore satisfies
\[
 N\le j < 17\big(5(17\cdot5N+36+2)+2\big)+36=7225N+3300 .
\]
Both \(h_j,h_{j+1}\) are odd. This is a written consequence of the algorithm and the bounds, separate from the next Lean theorem.

### Independent parity proof by even and odd indices

The Lean theorem `Parity.pairs` does not rely on continued fractions. Here is its short argument. Work over the binary field and write \(V_i=w_{2i}\bmod 2\). Then \(V_{2i}=V_i\), \(w_{2i+1}\equiv 1+V_i\). Let \(\lambda_W,\lambda_V\) be the moment functionals for word parity and \(V\).

If \(H_{2m}\) is invertible with \(m>0\), take its monic orthogonal polynomial \(P\) of degree \(2m\). Write
\(P(X)=A(X^2)+(1+X)B(X^2)\) with \(A\) monic of degree \(m\) and \(\deg B<m\). Put \(a=A(1)\), \(b=B(1)\). The even test monomials and the sums of paired tests give
\[
 \lambda_V(X^j A)=b,\qquad
 \lambda_V(X^j(1+X)B)=a \qquad(0\le j<m).
\]
If \(H_{2m+1}\) were also invertible, the next even test would give \(\lambda_V(X^m A)=b+1\). Now
\(b=\lambda_V(A)=\lambda_V(A^2)=ab+1\), forcing \(b=1,a=0\).
Write \(A=(1+X)D\). The first set of tests gives \(\lambda_V(AB)=b^2=1\) and the second gives \(\lambda_V(AB)=aD(1)=0\), a contradiction.

## 4. An obstruction for every rational transform in characteristic two

Let \(K=\mathbb F_2(T,G)\), with \(G\) as above. This contains the four proper indicator series and equals the field generated by them over \(\mathbb F_2(T)\). **Every proper \(Y\in K\) has infinitely many vanishing Hankel determinants over \(\mathbb F_2\).** This includes all rational combinations, rational filters and shifts of the four series.

For \(Y=xs(x)\), \(x=1/T\), suppose every positive-order determinant of \(s\) is nonzero. Then
\[
 (1+x)s=1+(xs)^2+x z(x)^2
\]
for a binary power series \(z\). This is the perfect linear complexity criterion, also given in [Allouche, Han and Niederreiter, Theorem 9](https://irma.math.unistra.fr/~guoniu/papers/p111plcp.pdf). There is a direct Lean proof here. A unit step gives \(s=1/(1+a x+x^2 r)\) with all determinants of \(r\) nonzero. Write \(\Lambda_0\) for the even section and
\(\Delta(s)=\Lambda_0((1+x)s)+1+xs\).
Calculation gives \(\Delta(s)=xs\Delta(r)\). Arbitrarily high divisibility by \(x\) forces \(\Delta(s)=0\).

The criterion becomes
\[
 (1+T)Y=1+Y^2+T Z^2. \tag{2}
\]
The Laurent series \(Z\) must belong to \(K\). Indeed \(K=K^2+T K^2\). The right side is a field since \(T^2\in K^2\), and contains \(G\) by the equation
\[
 G=(1+T)^{-2}+(1+T)(G^2+G^4+T^4G^8). \tag{3}
\]
The even and odd parts are unique in the ambient Laurent series field at infinity.

Equation (3) is (1) in Laurent coordinates. It also has a root in \(\mathbb F_2[[T]]\) with constant term 1. Iterating its right side from 1 doubles the positive order of agreement at each step or does better. See `Perfect.place`. Irreducibility gives an embedding of \(K\) into \(\mathbb F_2((T))\) at zero. Consequently (2) there would yield power series \(p,q,r\), \(q\ne0\), with
\[
 (1+T)pq=q^2+p^2+Tr^2 .
\]
The constants of \(p,q\) must both be zero. The coefficient of \(T\) then forces the constant of \(r\) to vanish. Divide all three by \(T\) and repeat, contradicting \(q\ne0\). This descent is `Perfect.obstruction`.

Finally, if all sufficiently large orders were normal, the continued fraction would eventually have only linear quotients. Removing finitely many outputs yields a proper element of the same field with every order normal, already excluded. Rational elements have eventually zero determinants by finite rank.

This rules out recovering a perfect parity sequence even with rational transformations in the whole field. It leaves open the possibility of controlling valuations above the first binary digit.

## 5. Contraction over prime powers

Let \(u\) be any moment sequence over a commutative ring and \(L(X^i)=u_i\). If \(\det H_d(u)\) is a unit, \(d\ge1\), solve
\[
 P=X^d+\sum_{i<d}a_iX^i,\quad C=\sum_{i<d}c_iX^i,\qquad
 L(X^jP)=0,\quad L(X^jC)=[j=d-1]\quad(j<d).
\]
Define \(P_0=P\), \(r_i=L(X^dP_i)\), \(P_{i+1}=XP_i-r_i C\). All \(P_i\) remain monic of degree \(d+i\) and orthogonal to degrees below \(d\). The exact identity is
\[
 \boxed{h_{d+n}(u)=h_d(u)\det H_n(r)\quad(n\ge0).}
\]
Replace the last \(n\) monomials by \(P_i\). The lower-left block vanishes. In the lower-right block put \(W_{ij}=L(X^{d+j}P_i)\). Then \(W_{i0}=r_i\) and
\(W_{i,j+1}=W_{i+1,j}+r_iL(X^{d+j}C)\).
Thus the block differs from \(H_n(r)\) by a unitriangular column change. The proof, existence and convolution are in `Contract.contract`, `Contract.unit_step` and `Contract.convolution`.

For computation write \(s=f/g=\sum u_i x^i,\ g(0)=1\), and reverse both polynomials to the common degree \(d\), giving \(A=x^dP(1/x)\) and \(B=x^dC(1/x)\). If brackets retain degrees below \(d\), the new moment series is
\[
 \sum r_i x^i=
 \frac{(Af-[As]_{<d}g)/x^{2d}}
      {(Bf-[Bs]_{<d}g)/x^{2d-1}} .
\]
Indeed the numerator divided by \(g\) generates \(L(X^{d+i}P)\). The denominator divided by \(g\) generates \(L(X^{d-1+i}C)\), starting at 1. The convolution follows from the displayed recurrence for \(W\).

At each step take \(d-1\) to be the first index where \(u_i\) is nonzero modulo \(p\). The leading block is triangular after reversal modulo \(p\), hence invertible over any \(\mathbb Z/p^b\). At interior orders \(j<d\) use a least-valuation pivot on the small \(H_j(u)\) to find the exact exponent. No division by a nonunit in the residue ring is used. If the pivot has gcd \(g_0\) with \(p^b\), the row multiplier is computed modulo \(p^b/g_0\), which suffices because the entire pivot row is divisible by \(g_0\).

The code rejects exhaustion of precision and gaps above the buffer of 128. For odd primes each accumulated multiply-add is below \(p^{2b}\le2^{64}\) before reduction. At 2 arithmetic wraps exactly at \(2^{64}\). All exponents obtained were strictly below the corresponding precision.

**Remaining problem.** This contracts every unit block. Its interior leading minors can still be singular over the rationals. An induction proving a finite upper bound on their valuations for the successive residual sequences would suffice. The binary block rule alone gives no such bound. For example, \(2102,2141\) are consecutive orders with odd determinants, and \(v_2(h_{2124})=22\), above the gap lower bound of 17. At \(n=960\) the three valuations are simultaneously \(10,2,2\).

## 6. Data and checks

In `profiles.csv` row \(n\) lists the three valuations, then the degrees of partial quotients **starting after cumulative degree \(n\)**. A blank indicates an interior order or the final row, where no next output was requested. The final column gives the binary coefficients of the actual quotient in \(T\), highest degree first. The column for \(\mathbb Q\) follows from the finite nonvanishing already established in Wave 1. The new valuation computation also certifies the degrees over that range. No exact integer determinant table was regenerated.

| Prime | Precision exponent | Maximum valuation through 8192 | First maximizer | Maximum quotient degree for starts below 8192 |
|---|---:|---:|---:|---:|
| 2 | 64 | 22 | 2124 | 39 |
| 3 | 20 | 9 | 534 | 7 |
| 5 | 13 | 6 | 4927 | 7 |
| 7 | — | — | — | 5 |
| 11 | — | — | — | 4 |

The verifier compares the unit block lengths to polynomial Euclidean division on the reversed word, checking every actual binary quotient separately against the algorithm in §3. The prefixes contain at least twice the largest cumulative degree checked. The original integer data agree at all 553 stored rows. In addition, enumerating all recodings over each field up to scalar normalization gives the following finite obstructions. A zero initial value already fails at order 1.

| \(p\) | Largest possible first singular order | A recoding attaining it |
|---:|---:|---|
| 2 | 2 | \((1,1,1,1)\) |
| 3 | 8 | \((1,2,1,2)\) |
| 5 | 21 | \((1,2,0,1)\) |
| 7 | 53 | \((1,2,4,5)\) |
| 11 | 82 | \((1,3,5,6)\) |

For the binary rank test, put \(a_n=h_n\bmod2\). The matrix
\[
 \big(a_{2^k n+r}\big)_{1\le n\le1024,\ 0\le k\le9,\ 0\le r<2^k}
\]
has all 1023 columns independent over \(\mathbb F_2\). This test uses only the binary continued fraction and bitwise elimination. A linear representation of dimension \(D\) reading binary digits factors this matrix through a space of dimension \(D\), by separating the digits of \(n\) and the suffix of length \(k\). This holds in either reading direction. Therefore such a representation, including a binary automaton with a state per basis vector, needs at least 1023 dimensions or states. This finite lower bound does not exclude automaticity.

For the three integer valuation sequences on rows \(0\le n<128\), \(0\le k\le6\), the ranks modulo 2 are \(127,126,127\), respectively. They also lower-bound ranks over the rationals for those data. All checks use the unshifted word.
