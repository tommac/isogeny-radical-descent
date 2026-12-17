# Finite descent for isogenies and étale cohomology over radical extensions

**[Published in certXiv.org](https://certxiv.org/abs/certxiv:2612.00119v1)** · certxiv:2612.00119v1 · 2026-12-17

Tom Maciejewski · [Linked PDF](article.pdf) · [LaTeX source](article.tex) · [Original verification snapshot](https://github.com/tommac/isogeny-radical-descent/tree/e0120364481aa7c0df16ebfdb5001ba9abbea593)

certXiv reports TCB-2 for the article. The Python replay passed at TCB-2 and the separate Lean kernel replay passed at TCB-0. The edition lists 15 verified declarations. The Lean proofs cover supporting results. The main theorems also rely on written arguments.

Adjoining all roots of elements of a field can give an infinite extension. The paper gives conditions under which a single finite extension controls the kernels of isogenies on every power of an abelian variety. A second unrestricted radical step can produce infinitely many nonisomorphic quotients.

## What was verified

The Lean project contains 82 supporting theorems. Its local build, axiom report and kernel replay are recorded in [verified.log](lean/verified.log). The main theorems use additional written arguments. The finite checks below cover selected computations. See the article for current journal checks and the scope of individual claims.

Run with Python 3.9 or later using only the standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B span.py
~~~

To reproduce the Lean checks, install elan and use the pinned Lean 4.35.0 toolchain and mathlib revision. The initial dependency download needs a network connection.

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

## Proof map and checks

| Part | Written argument | Lean coverage |
| --- | --- | --- |
| §2 | Bound on the cyclotomic kernel using the trace pairing and two sets of primes | RadicalDigits checks the finite eigenvalue orbits |
| §§3–4 | Frobenius, tame inertia, specialization, odd-degree finiteness and freeness | RadicalDigits checks bounded digits. EvenDescent checks the common power and centrality arguments |
| §5 | Finiteness transfers from all finite extensions. Application to geometric Brauer groups | Written proof only |
| §6 | Prime-power descent via a common module, Fontaine–Laffaille theory and the Sen operator | EvenDescent checks abstract p-group obstructions and fixed-point descent |
| §7 | Uniform Tate comparison, span of the Galois image, descent of kernels, targets and homomorphisms | IsogenyDescent checks the orbit test, saturation, congruence transfer and stability of additive subgroups in powers of ℓ-primary quotients |

The Python script checks the basis-orbit criterion on 15 subgroup inclusions modulo two and 228 inclusions modulo four. Over the two-element field it also exhausts the 67 subspaces of the diagonal square. The arithmetic centralizer bounds and congruence matching are hypotheses in the Lean transfer result.

## Suggested citation

Tom Maciejewski. “[Finite descent for isogenies and étale cohomology over radical extensions](https://certxiv.org/abs/certxiv:2612.00119v1).” *certXiv*, 2026, certxiv:2612.00119v1. [BibTeX](citation.bib)

The distribution PDF adds a clickable edition link on page one. The archived edition at certXiv preserves the original submission. The mathematical text is identical.
