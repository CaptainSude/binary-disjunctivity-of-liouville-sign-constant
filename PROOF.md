# Binary disjunctivity of the Liouville-sign constant

**Lean checks the full deduction from eleven external declarations.** The initial graph, the lift and the short-interval conclusion for Liouville are now derived in the core. The external declarations include Dirichlet GRH and several mathematical translations of published results into the project's definitions. They have not been proved in this project. See [External results and their Lean statements](LITERATURE.md) for exactly what is assumed and what still needs independent mathematical review.

## Statement

Let $\Omega(n)$ count the prime factors of $n$ with multiplicity. Define

$$
\xi=\sum_{n\ge 1} \frac{\Omega(n)\bmod 2}{2^n}.
$$

The digit is 0 for Liouville sign $+1$ and 1 for sign $-1$. For every finite binary word and every starting bound, the canonical binary expansion of $\xi$ contains that word at some position at least as large as the bound. The result is about occurrence. It gives no assertion of normality.

[Digits](Liouville/Digits.lean) defines the number using Mathlib's `Real.ofDigits` and proves that `Real.digits` recovers each prescribed bit. In particular the choice of binary expansion is checked. The [final theorem and sign-pattern corollary](Liouville/TowerLiterature.lean) are

```lean
import Liouville.TowerLiterature

#check Liouville.Literature.disjunctive
-- Liouville.Disjunctive Liouville.number
#check Liouville.Literature.all_sign_patterns
#print axioms Liouville.Literature.disjunctive
```

## What was checked

| Check | Result |
| --- | --- |
| [Core theorem](Liouville/LaunchFinish.lean) | `Liouville.disjunctive_of_literature` takes ten explicit mathematical inputs. |
| [Core audit](AuditFast.lean) | 13,213 project declarations including generated names use only `propext`, `Classical.choice` and `Quot.sound`. |
| [Literature application](Liouville/TowerLiterature.lean) | Eleven external declarations supply those inputs. The same GRH declaration is used by two implications. |
| [Endpoint audit](AuditLiterature.lean) | Checks the statement with the number and digits unfolded. Fails if any dependency is added or removed from the documented list. |
| [Verification log](verification.txt) | The build and both audits passed. [The literature log](literature-audit.txt) ends with the conclusion and its exact axiom list. |

The general formalization is conditional on the external statements. No proof of Levent's GRH input is linked. Several external statements bundle standard corollaries or coordinate conversions. Their validity in these exact forms is the main review obligation. Neither binary disjunctivity nor a Liouville-specific nilsequence cancellation result is a declared axiom.

## Proof guide

1. [Construct the initial graph](INITIAL-GRAPH.md) from correlations on separated windows. The proof selects a common residue, counts the exceptions on divided windows, and deduces positive edge density from a one-pair local sieve.
2. [Lift the graph](LOCAL-TOWER.md) through a sequence of lattice scales while retaining prescribed left errors on many original edges.
3. [Remove rational coefficients](COEFFICIENTS.md) using the expansion estimate for linear congruences and the two-step group law.
4. [Build the logarithmic mesh](LOG-MESH.md) and handle the nonabelian obstruction and the abelian torus correlations.
5. [Close the dimension induction](Liouville/NilCatalogFinish.lean) and use the [catalog reduction](Liouville/ReturnBridge.lean) to exclude a missing binary word. [Development notes](DEVELOPMENT.md) give the detailed arguments behind the earlier reductions, including the harmonic averages, character estimates and prediction argument.

## Reproduce

Use Lean and Mathlib v4.24.0 as pinned in the project. The source archive omits build caches. From the extracted project directory, with Elan installed, run

```bash
bash scripts/cache.sh
bash verify.sh
```

The first command downloads cached Mathlib artifacts. [verify.sh](verify.sh) builds the core and the optional literature module, then runs both Lean audits. Importing just `Liouville` exposes the core theorem with explicit hypotheses. The optional import above adds the external declarations. The longer [Audit.lean](Audit.lean) lists 3,864 individual axiom queries, with their [saved output](audit.txt).
