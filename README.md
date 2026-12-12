# Binary Continued Fraction, 2-Mahler Structure, and Lean 4 Verification for Shallit's Morphic Hankel Determinants

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120761.svg)](https://doi.org/10.5281/zenodo.25120761)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](https://lean-lang.org/)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--0915--1481-A6CE39)](https://orcid.org/0009-0002-0915-1481)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))  
**Detailed Mathematical Notes:** [`NOTES.md`](NOTES.md)

## Summary of Results

This repository investigates Jeffrey Shallit's open problem (#9) on whether all Hankel determinants $h_n = \det(w_{i+j})_{0 \le i,j < n}$ of the fixed point $\mathbf{w} = 1223231423141232\dots$ of the $2$-uniform morphism $1 \mapsto 12,\; 2 \mapsto 23,\; 3 \mapsto 14,\; 4 \mapsto 32$ are nonzero.

1. **Exact Binary Continued Fraction & Scale-Invariant Odd Pairs ([`lean/Wave2.lean`](lean/Wave2.lean), [`NOTES.md`](NOTES.md)):**
   - Proves in Lean 4 that $2 \mid h_{2m} h_{2m+1}$ for every $m \ge 1$ and determines the exact binary Laurent continued fraction modulo $2$ ($L S^3 L v^3$ followed by concatenations of $L S^k Q R$ or $Q S^k L R$).
   - Proves that for every $N \ge 1$, there is an odd index $j \in [N, 7225N + 3300)$ such that **both $h_j$ and $h_{j+1}$ are odd**, and proves that every fixed shift has arbitrarily large odd Hankel determinants.
   - Proves parity-gap rigidity: for consecutive odd indices $d < e$ with $e - d \ge 3$, $d$ is even, $e - d \equiv 3 \pmod 4$, and $2^{\min(n-d, e-n)} \mid h_n$ inside the gap.
2. **Exact 2-Mahler Order, Transcendence & Mod-$p$ Obstructions:**
   - Minimal inhomogeneous linear $2$-Mahler order is $3$ for every nonconstant recoding; the generating series has algebraic degree $8$ modulo $2$ and is transcendental over $\mathbb{Q}(x)$ and over every odd prime field $\mathbb{F}_p(x)$.
   - Every letter assignment modulo $2, 3, 5, 7, 11$ has a singular Hankel order by $2, 8, 21, 53, 82$ respectively, showing that simple fixed-prime modular reductions cannot settle all orders globally.
   - Formalizes the Schur-complement block contraction over arbitrary commutative rings in Lean 4.
3. **Lean 4 & High-Order Exact Computational Verification:**
   - **`lean/Hankel.lean`** (1,385 lines, 14 `#print axioms` checks): Kernel-verifies all orders $1 \le n \le 512$ over $\mathbb{Z}$ (and mod $251$), plus unboundedness and parity-gap theorems.
   - **`lean/Wave2.lean`** (1,126 lines, 24 `#print axioms` checks): Kernel-verifies the indicator system, scalar Mahler equation, octic mod-$2$ algebraicity, Schur-complement contraction, binary continued fraction, and binary function-field obstruction.
   - All **38** `#print axioms` reports across both files (2,511 lines total, 0 `sorry`, 0 `native_decide`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
   - Independent exact integer computations agree through $n = 552$ (plus all $305{,}256$ shifted submatrices in the first $1{,}104$ letters), exact $v_2, v_3, v_5$ valuations are computed through $8{,}192$, and exact modular verification confirms $h_n \not\equiv 0 \pmod{2^{31}-1}$ for all $1 \le n \le 131{,}072$.

## Scope & Transparency Disclosure
- **Open Status:** The full all-orders integer nonvanishing conjecture remains open (ruling out vanishing of interior unit-block minors over $\mathbb{Q}$ for arbitrary $n$ is unresolved).
- **AI-Assisted Workflow:** Developed with AI-assisted mathematical exploration, Python/C++ verification, and Lean 4 formalization. Independent peer review and issue reports are warmly welcome.

## Reproduction
```bash
# Lean 4 verification (with a Lean v4.33.1 + Mathlib checkout)
LEAN_NUM_THREADS=2 lake --dir /path/to/mathlib-v4.33.1 env lean lean/Hankel.lean
LEAN_NUM_THREADS=2 lake --dir /path/to/mathlib-v4.33.1 env lean lean/Wave2.lean

# Python exact verification scripts
python3 scripts/verify.py
```
