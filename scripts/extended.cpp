// Produce a finite Jacobi fraction over F_(2^31-1), then check all moments
// independently by multiplying its polynomial matrices in a balanced tree.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Vec = std::vector<U>;
constexpr U p = (U(1)<<31) - 1;
constexpr std::size_t N = 1u<<17;
static_assert(sizeof(mp_limb_t)==8 && GMP_NUMB_BITS==64);
static_assert(N <= (1u<<18));

void require(bool ok, const char* what) {
    if (!ok) throw std::runtime_error(what);
}
inline U reduce(U s) { // s <= 2*(p-1)^2+p-1 < 2^63, two folds suffice.
    s = (s & p) + (s >> 31);
    s = (s & p) + (s >> 31);
    return s >= p ? s-p : s;
}
U inverse(U x) {
    U y=1;
    for (U k=p-2, a=x; k; k>>=1, a=(a*a)%p)
        if (k&1) y=(y*a)%p;
    require(y*x%p==1, "noninvertible pivot");
    return y;
}

std::vector<U> prefix() {
    Vec w{1};
    constexpr U left[]={0,1,2,1,3}, right[]={0,2,3,4,2};
    while (w.size()<2*N) {
        Vec next;
        next.reserve(2*w.size());
        for (auto c:w) {next.push_back(left[c]); next.push_back(right[c]);}
        w.swap(next);
    }
    return w;
}

struct Fraction { Vec a,b,h; };
Fraction generate() {
    Vec x=prefix(), y(2*N+2), z(2*N);
    Fraction f{Vec(N),Vec(N),Vec(N+1,1)};
    // x[j]=L(t^(i+j)P_i) and y[j]=L(t^(i-1+j)P_(i-1)).
    for (std::size_t i=0; i<N; ++i) {
        if (!x[0]) {
            std::cerr<<"divisible pivot, order "<<i+1<<"\n";
            throw std::runtime_error("this modulus fails");
        }
        f.h[i+1]=f.h[i]*x[0]%p;
        U b = i ? p - (x[0]*inverse(y[0]))%p : 0;
        U a = (p - ((x[1]+b*y[1])%p)*inverse(x[0])%p)%p;
        f.a[i]=a; f.b[i]=b;
        require(!i || (b && (x[0]+b*y[0])%p==0), "bad b");
        require((x[1]+a*x[0]+b*y[1])%p==0, "bad a");
        const std::size_t len=2*(N-i)-2;
        for (std::size_t j=0; j<len; ++j)
            z[j]=reduce(x[j+2]+a*x[j+1]+b*y[j+2]);
        y.swap(x); x.swap(z);
    }
    return f;
}

// Each nonnegative polynomial coefficient occupies two GMP limbs, base 2^128.
// With degree <= 2N+2, each sum of two convolutions has coefficients below
// 2*(2N+3)*p^2 < 2^82. No carry can cross between coefficients.
using Poly = mpz_class;
using Mat = std::array<Poly,4>;
U coeff_mod(const Poly& x, std::size_t j) {
    U lo=mpz_getlimbn(x.get_mpz_t(),2*j), hi=mpz_getlimbn(x.get_mpz_t(),2*j+1);
    require(hi < (U(1)<<18), "packing bound");
    // 2^64 == 4 mod p.
    return (lo%p+4*hi)%p;
}
Poly normalize(const Poly& x) {
    std::size_t n=(mpz_size(x.get_mpz_t())+1)/2;
    Vec limbs(2*n);
    for (std::size_t j=0;j<n;++j) limbs[2*j]=coeff_mod(x,j);
    Poly y;
    mpz_import(y.get_mpz_t(),limbs.size(),-1,sizeof(U),0,0,limbs.data());
    return y;
}
Mat reconstruct(const Fraction& f, std::size_t l, std::size_t r) {
    if (r==l+1) {
        U b = r==N ? 0 : f.b[r];
        return {1+(Poly(f.a[l])<<128),Poly(b)<<256,1,0};
    }
    std::size_t m=(l+r)/2;
    Mat x=reconstruct(f,l,m), y=reconstruct(f,m,r), w;
    for (int i:{0,2}) for (int j:{0,1})
        w[i+j]=normalize(x[i]*y[j]+x[i+1]*y[j+2]);
    return w;
}
void verify(const Fraction& f) {
    require(f.a.size()==N && f.b.size()==N && f.h.size()==N+1, "size");
    // Rebuild each letter from binary digits. No moment array from generation.
    Vec limbs(4*N);
    for (std::size_t i=0; i<2*N; ++i) {
        U c=1;
        for (std::size_t k=N; k; k>>=1)
            if (i&k) c=c==2 ? 3 : c==3 ? 4 : 2;
            else c=c==2 ? 2 : c==4 ? 3 : 1;
        limbs[2*i]=c;
    }
    Poly moments;
    mpz_import(moments.get_mpz_t(),limbs.size(),-1,sizeof(U),0,0,limbs.data());
    auto m=reconstruct(f,0,N);
    Poly product=m[0]*moments;
    require(coeff_mod(m[0],0)==1, "normalization");
    for (std::size_t i=0;i<2*N;++i)
        require(coeff_mod(product,i)==coeff_mod(m[2],i),"moment mismatch");
    // The independently checked fraction gives h_n as the product of the
    // squared norms, each norm obtained by multiplying its predecessor by -b_i.
    U norm=1,h=1;
    for (std::size_t i=0;i<N;++i) {
        if (i) {
            require(f.b[i] && f.b[i]<p,"degenerate continued fraction");
            norm=norm*(p-f.b[i])%p;
        }
        h=h*norm%p;
        require(h && h==f.h[i+1],"determinant mismatch");
    }
    std::ifstream csv("values.csv");
    std::string line, index, value;
    std::getline(csv,line);
    std::size_t count=0;
    while (std::getline(csv,line)) {
        std::stringstream row(line);
        std::getline(row,index,','); std::getline(row,value,',');
        require(std::stoul(index)==count && count<=N,"CSV order");
        Poly exact(value);
        require(mpz_fdiv_ui(exact.get_mpz_t(),p)==f.h[count],"integer cross-check");
        ++count;
    }
    require(count==553,"incomplete CSV");
    std::cout<<"Jacobi product checks "<<2*N<<" coefficients. All orders 1.."<<N
             <<" nonzero modulo "<<p<<". Last residue "<<h<<".\n";
}
int main() {
    for (const char* key: {"OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"})
        require(std::getenv(key) && std::string(std::getenv(key))=="1","thread setting");
    for (U i=2;i*i<=p;++i) require(p%i!=0,"prime check");
    verify(generate());
}
