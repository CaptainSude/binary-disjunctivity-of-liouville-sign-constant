# The Liouville-Sign Constant Is Binary Disjunctive

[![Verify Lean](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/actions/workflows/verify.yml/badge.svg?branch=main&event=push)](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/actions/workflows/verify.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-28546E)](lean-toolchain)
[![Paper · PDF](https://img.shields.io/badge/Paper-12_pages-006B62)](paper/liouville.pdf)

**Every finite binary word occurs arbitrarily far out in the digits of this number**, assuming [eleven external statements](LITERATURE.md), including the generalized Riemann hypothesis for Dirichlet $L$-functions. The Lean proof checks the deduction from these inputs. Several translations from the cited papers into the precise hypotheses still need independent mathematical review.

[Read the paper](paper/liouville.pdf) · [Explore the proof](paper/README.md) · [Inspect the assumptions](LITERATURE.md) · [Run the checks](#verify-it-yourself)

## From prime factors to digits

Count the prime factors of each positive integer, including repetitions. Write **0** for an even count and **1** for an odd count. For instance, $12=2^2\cdot 3$ gives a 1, and $14=2\cdot 7$ gives a 0.

![The first 24 digits are 011010110011100011110010. The word 1100 appears at positions 7, 12 and 19.](docs/digits.svg)

The highlighted word `1100` starts at positions **7, 12 and 19**. The theorem lets you pick *any* finite word and *any* starting bound. There is another copy beyond that bound.

With $\Omega(n)$ denoting the count and $\lambda(n)=(-1)^{\Omega(n)}$ the Liouville function, the number is

$$
\xi=\sum_{n\ge 1}\frac{1-\lambda(n)}{2^{n+1}}
     = (0.011010110011100011110010\ldots)_2.
$$

This is **binary disjunctivity**. The frequencies of the words, and hence normality, remain open here.

## How the proof works

Suppose a word of length $k$ stops appearing. Odd logarithmic Chowla also makes the opposite sign pattern rare. Together, these facts let us predict roughly two signs per block of $k$ sites, with few errors.

The key is to **condition on the number of prime divisors in a chosen band**. On integers with exactly $j$ such divisors, averaging over the choices of a prime to divide out gives a mean square error proportional to $1/j$. This produces a prediction that survives at every scale. A short-interval cancellation argument rules it out.

| Start here | What to look for |
| --- | --- |
| [Paper, pages 1–5](paper/liouville.pdf) | The missing word, the variance identity in equation (4), and the contradiction |
| [Paper, pages 6–11](paper/README.md) | The graph of correlated intervals, lattice refinement and the shared frequency |
| [Paper, page 12](LITERATURE.md) | The eleven inputs and their mathematical sources |
| [Proof guide](PROOF.md) | The formal theorem, technical notes and verification records |

## What the green check means

The [workflow](.github/workflows/verify.yml) builds the project and runs two checks on every push and pull request.

1. **Core proof.** [The core theorem](Liouville/LaunchFinish.lean#L22) takes ten mathematical hypotheses as arguments. [The first audit](AuditFast.lean) checks the imported project declarations for dependencies beyond Lean’s `propext`, `Classical.choice` and `Quot.sound`.
2. **Application.** [The final theorem](Liouville/TowerLiterature.lean#L65) supplies those hypotheses using eleven external declarations. [The second audit](AuditLiterature.lean) unfolds the digit statement and checks the exact axiom list. Two implications use the same GRH input.

A green check certifies these steps. The [external statements](LITERATURE.md) are assumed in this repository. The [verification log](verification.txt) records the original local run.

## Verify it yourself

With [Elan](https://github.com/leanprover/elan) installed, run

```bash
git clone https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant.git
cd binary-disjunctivity-of-liouville-sign-constant
bash scripts/cache.sh
bash verify.sh
```

The project pins Lean and Mathlib to **v4.24.0**. The cache step speeds up the first build. Lake can compile missing dependencies from source.

To inspect the conclusion in Lean, open a file in the project after building and enter

```lean
import Liouville.TowerLiterature

#check Liouville.Literature.disjunctive
#check Liouville.Literature.all_sign_patterns
#print axioms Liouville.Literature.disjunctive
```

[Digit definitions](Liouville/Digits.lean) · [Paper source and figures](paper/) · [Technical notes](DEVELOPMENT.md) · [Report an issue](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/issues)
