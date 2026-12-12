# Rational coefficients after the lift

The [core theorem](Liouville/CoeffNormalize.lean) is `Liouville.Coeff.normalize`. Given a [sequence of original graphs](Liouville/TowerSequence.lean), a [rational two-step coordinate law](Liouville/CoeffModel.lean), the prime-counting input and the linear congruence estimate, Lean constructs an element of `Normalized A C`. The [literature theorem](Liouville/TowerLiterature.lean) supplies the two analytic inputs. The class-two chart and the graphs are explicit arguments.

## What comes out

The construction runs the [local tower](LOCAL-TOWER.md) and retains a sequence of edge sets of size at least $\delta Y|Q|^2$ for one fixed $\delta>0$. The spacing multiplier $m$ ultimately exceeds each fixed power of $Y$. The [rescaled paths](Liouville/CoeffRescale.lean) are evaluated at $t/m$. The original left errors are evaluated at the same rescaled argument. Write $W=mL$ and $R=\lfloor W\rfloor$. The floor is used only for coefficient bounds. Eventually $0<R\le W<R+1$, and $R$ too dominates every fixed power of $Y$.

In the coordinates of the two layers write the operation as
$$
(x,y)(x',y')=(x+x',y+y'+B(x,x')).
$$
Here the bilinear form $B$ includes any factor $1/2$ in the coordinate law. The theorem constructs polynomial fields $r,s$ of bounded degree and fixed bounded denominators on the incident vertices. Right multiplication by $(-r,-s)$ gives
$$
x'=x-r,\qquad y'=y-B(x,r)-s.
$$
Both fields have order-$j$ coefficients bounded by $Y^{O(1)}R^{-j}$, with a fixed exponent for each coordinate and order. The horizontal degree is at most $N$ and the vertical degree at most $2N$. The two [edge identities](Liouville/CoeffLayer.lean) retain the original left error. Each right correction has degree zero and bounded rational denominator on all retained edges for sufficiently large indices. The conclusions are equalities and bounds on coordinate polynomials. No existence of a group element with arbitrary prescribed coordinates is required in this proof.

## From a single coefficient to a fixed denominator

1. [Prune](Liouville/CoeffCore.lean) to a high-degree subgraph. [Iterate](Liouville/CoeffIteration.lean) walks recording the two products of primes, avoiding previously used prime divisors. [Multiplicity](Liouville/CoeffMultiplicity.lean) bounds the number of predecessors of a label. A collision at one vertex with different ratios yields a rational approximation by [telescoping](Liouville/CoeffWalk.lean). The walk length is the least $k$ with $P_0^k\ge Y^2$, where $P_0$ bounds the band. Then $P_0^k\le Y^3$.
2. [Thin the graph](Liouville/CoeffThinCompatible.lean) at primes dividing the denominators. The remaining approximations satisfy the exact congruence, with a common reduced denominator at the two ends. The numerator size plays no role.
3. [Choose a divisor](Liouville/CoeffRootsAll.lean). For fixed $j,n>0$, every sufficiently large $d$ has a divisor $e$ with at most $C(j,n)$ roots of $z^j=1$ in the units and at most $\varphi(e)/n$ such roots. A large prime factor gives at most $j$ roots. With only small prime factors, take a prime power crossing $(2n)^j$ for the first time. In either case there are $n$ small units with distinct $j$-th powers. Their cosets of the kernel are disjoint.
4. [Linearize](Liouville/CoeffRatio.lean) the powered congruence modulo $e$ up to a root of unity. Apply the linear estimate separately to each root. Sparsity controls the main term and the absolute bound controls the error. [Sum](Liouville/CoeffReject.lean) over the original denominator classes. This avoids assuming an expansion theorem for $j$-th powers.
5. [Combine the losses](Liouville/CoeffFinite.lean) and [choose parameters](Liouville/CoeffUniform.lean). The [single coefficient theorem](Liouville/CoeffRemoval.lean) keeps at least half of the input density lower bound. A finite family uses successive restrictions and a common multiple of the resulting denominators.

## Two layers

[Interpolation](Liouville/CoeffIntegral.lean) gives denominator $N!$ for each coefficient of an integer-valued polynomial of degree at most $N$. The [window bound](Liouville/CoeffWindow.lean) gives the required coefficient estimates from a uniform bound on the left path on $|qt/W-x|\le1$. [Packing](Liouville/CoeffPack.lean) treats the constant term by an integer floor. It also proves that a controlled polynomial with fixed rational denominators has no positive-degree coefficients for large indices.

The horizontal step gives a bounded horizontal path and a constant horizontal correction $g'=g-r_q+r_p$. Here $r_q$ and $r_p$ denote the pulled-back vertex fields on the two ends. The vertical right correction $f$ becomes
$$
f+B(r_p,g')-B(g,r_q)
$$
before the final central adjustment. [Transport](Liouville/CoeffTransport.lean) proves this identity. The [central argument](Liouville/CoeffCentral.lean) now applies the same scalar reduction, since the cross terms involving the corrected horizontal paths and the left errors have controlled coefficients. The final central correction is also constant.

## Scope

[The new disjunctivity reduction](Liouville/NilCatalogNormalized.lean) uses these results. The subsequent [mesh argument](LOG-MESH.md) proves the required coordinate conversion on the normalized data. The [initial graph construction](INITIAL-GRAPH.md) supplies the original graphs.
