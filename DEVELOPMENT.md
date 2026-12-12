# Development notes and earlier reductions

These notes preserve the history of the project. Some earlier sections describe open conditions at the time of that reduction. See the [current proof status](README.md) and [exact external assumptions](LITERATURE.md) for the final statement.

### From the initial graph to disjunctivity

**[The conversion after the lift](LOG-MESH.md) is proved.** [Initial.realize](Liouville/NilCatalogInitial.lean) takes a graph on the original windows, with the sieve grouping, rational coordinate model and the appropriate horizontal exclusion or torus correlations. Lean constructs the logarithmic mesh, verifies the derivative comparisons and finite color relations, and returns the obstruction or the twist data. The obstruction and twist arguments in the library then apply.

### Rational coefficient removal

**[The class-two reduction](COEFFICIENTS.md) is proved in Lean** from the same original graphs with a rational bilinear coordinate law. [Coeff.normalize](Liouville/CoeffNormalize.lean) performs the lift, rescales the paths, and normalizes both layers. It gives a positive density of edges with constant right corrections and the original left errors evaluated at the rescaled argument. The [scalar theorem](Liouville/CoeffRemoval.lean) uses a divisor of each large denominator to apply the linear congruence estimate. The [class-two calculation](Liouville/CoeffTransport.lean) explicitly transports the central coefficient when the horizontal one is removed.

[The revised disjunctivity theorem](Liouville/NilCatalogNormalized.lean) uses this construction and [transfers edge density](Liouville/CoeffPaint.lean) to a mesh on any subsequence tending to infinity, given its labels, cells and colors. The mesh and both alternatives are constructed by the subsequent argument above.

### Local tower theorem

**[The local tower theorem](LOCAL-TOWER.md) now has a Lean proof** for a [sequence of finite graphs](Liouville/TowerSequence.lean) in a fixed coordinate model. The [core theorem](Liouville/LocalTower.lean) uses the prime number theorem and the modulus-one expansion estimate as explicit inputs. The [literature version](Liouville/TowerLiterature.lean) supplies both. For one sequence $M$ with $M\ge Y^s$ eventually for each fixed $s$, a positive fraction of the original edges keep their prescribed left errors after changing the lattice to $M^{-1}\mathbb Z$. Lean constructs the intervening schedules and verifies the numerical estimates.

### What the new proof uses

1. [NilCatalogInputs](Liouville/NilCatalogInputs.lean) converts the dual approximation, inverse theorem at unit scale and circle factor into the inputs for [NilCatalogGraph](Liouville/NilCatalogGraph.lean). [NilCatalogMasked](Liouville/NilCatalogMasked.lean) allows a bounded periodic weight, chosen separately on each interval, to multiply the observable. It also proves the dimension-zero case. The [maximal estimate](Liouville/NilCatalogMaximum.lean) controls all subintervals using shorter blocks. The [induction](Liouville/NilCatalogFinish.lean) applies it to lower-dimensional charts. The chosen test sequence can therefore exclude correlations with arbitrary periodic weights and with any path or observable at the specified complexity.
2. The [transfer reduction](Liouville/NilCatalogTransfer.lean) uses the previously proved prime-band selection and the lower-dimensional exclusions. The [earlier graph reduction](Liouville/NilCatalogTowers.lean) asks for a sequence of the original graphs and a way of extracting coordinates after the lift. [TowerAlignment](Liouville/TowerAlignment.lean) constructs the series of finite tower inputs from these graphs.
3. The [finite tower](Liouville/TowerScenario.lean) now supplies the outputs on this route. [TowerRescale](Liouville/TowerRescale.lean) proves the change of scale by $1/M$, the original integer congruence and the new lattice relation. [TowerSeries](Liouville/TowerSeries.lean) promotes the finite bound to growth beyond each fixed power when the repetition schedule permits it.
4. The [coordinate interface](Liouville/TowerSubsequence.lean) permits another subsequence. [TowerTrace](Liouville/TowerTrace.lean) counts the retained edges represented on the mesh. [TowerPaint](Liouville/TowerPaint.lean) transfers the prime band and the uniform density bound. [ShiftDense](Liouville/ShiftDense.lean) derives the required bin supply directly from positive total edge density. [ShiftMass](Liouville/ShiftMass.lean) combines this with the prime-twist estimate. These steps connect the tower to the earlier nonabelian obstruction and abelian twist argument.

### Finite tower

[Scenario.lift](Liouville/TowerScenario.lean) takes a graph on separated real vertices, a path system, expansion estimates, numerical inequalities and a [Plan](Liouville/TowerPlan.lean) at each sufficiently dense state. It returns an integer $M\ge L^T$, a lattice correction at every vertex and a positive fraction of the edges with precisely the original left errors.

* [ClusterPackGrowth](Liouville/ClusterPackGrowth.lean) obtains the seed count. [ClusterPackBridge](Liouville/ClusterPackBridge.lean) constructs a covering of the large cliques and controls roots where their union might fail to be a clique. [TowerCover](Liouville/TowerCover.lean) applies these estimates to the terminal stage.
* [ReplicateSchedule](Liouville/ReplicateSchedule.lean) controls source and target images in both orientations with one common lifting prime. The [deletion bound](Liouville/ReplicateLoss.lean) sums the costs of the exceptional roots, the eligibility threshold, and the two pruning estimates. [TowerLaunch](Liouville/TowerLaunch.lean) assembles the seed, propagation and exception estimates.
* [TowerMarch](Liouville/TowerMarch.lean) produces nested sets from these propagated clusters. [TowerPassage](Liouville/TowerPassage.lean) finds a thin boundary, yielding a cut when the complement is large and a lift when it is small.
* [StrongClosureLaws](Liouville/StrongClosureLaws.lean) proves the schedule laws from geometric bounds. [StrongClosureChart](Liouville/StrongClosureChart.lean) handles the errors in the compositions. [RigidBand](Liouville/RigidBand.lean) proves the bad-prime estimates using polynomial root counts and coprime integrality. [RigidCover](Liouville/RigidCover.lean) provides the terminal construction under coordinate hypotheses. The [plan construction](Liouville/TowerScreenPlan.lean) combines them using the coordinate model and the original one-sided edge bound.

* [TowerMixed](Liouville/TowerMixed.lean) proves an integrality property for a rational polynomial $F(n,k)$. A denominator $d$ can be chosen so that $d\mid k(n-m)$ forces $F(n,k)-F(n,0)-F(m,k)+F(m,0)$ to be integral. [TowerCycle](Liouville/TowerCycle.lean) finds $i,j$ with $a^i\equiv a^{i+j+1}\pmod d$ and uses $m=a^{j+1}n$. Under the polynomial membership hypothesis [Charts](Liouville/TowerLattice.lean), a path integral on $ua\mathbb Z$ therefore has an $a^i$-th power integral on $u\mathbb Z$. [TowerCRT](Liouville/TowerCRT.lean) proves both lattice identities for coprime spacings. Bézout applies to powers of the same element and does not require the ambient group to commute.
* [TowerSimultaneous](Liouville/TowerSimultaneous.lean) proves that one right correction at a vertex works simultaneously for all links of a nonempty cluster. [TowerEdge](Liouville/TowerEdge.lean) transfers the improvement across a copied edge. [TowerGraph](Liouville/TowerGraph.lean) preserves the prescribed left error at every retained edge when the lattice spacing changes from $1/M$ to $1/(Mr)$. The rigidity assumption says the indicated conjugate, if integral at all integers, is a constant central lattice element.
* [TowerPotential](Liouville/TowerPotential.lean) uses the invariant $(T+i)c w\le T\delta^2$ for $i$ lifts remaining, relative vertex count $w$ and edge density $\delta$. [TowerCut](Liouville/TowerCut.lean) shows that either the larger side preserves density or the smaller side retains at least three quarters of it, provided the cut loses at most $\delta W$ times one quarter of the smaller vertex count. Since the smaller side at least halves $w$, the squared-density invariant survives. Each lift may lose a relative fraction $\xi$ with $4T\xi\le1$. Expansion $\delta\le Kw+\tau/4$ and $2K\tau\le c$ prevent the density crossing below $\tau$.
* With $w=|A|/Y$, $\delta=|E|/(|A|W)$ and each lift multiplier at least $L$, the [finite iteration](Liouville/TowerFinish.lean) yields $M\ge L^T$ and at least $\tau^2 YW/(2K)$ original edges. The final corrections are integral on $\mathbb Z$. The [lift-or-cut alternative](Liouville/TowerCut.lean) used by this earlier result is now derived by Scenario.lift from the local plan and expansion hypotheses.

## Earlier formula endpoint

[disjunctive_of_formula_catalogs](Liouville/PrefixBridge.lean) proves **Disjunctive number** from OddInput, Prefix.FormulaInput and, for every $k\ge4$, DenseInput and eligible charts satisfying ChartInverse and LatticeSieveCatalogs. These chart and catalog hypotheses include original work on local lifting and geometry.

### One estimate for the character sums

[FormulaInput](Liouville/PrefixFormula.lean) asks that for each fixed positive modulus and each Dirichlet character $\chi$ there be $C_\chi>0$ such that for all sufficiently large real $x$, uniformly for all real $v$,
$$
\left|\sum_{1\le n<x}\Lambda(n)\chi(n)n^{iv}
-\mathbf{1}_{\chi\ {\rm principal}}\frac{x^{1+iv}}{1+iv}\right|
\le C_\chi x^{3/4}\log^3(x(2+|v|)).
$$
This is an explicit hypothesis. Neither this estimate nor its derivation from GRH has been formalized here. The modulus-one instance gives Explicit.PsiEstimate. The triangle inequality gives DirichletBounds.AllPsi.

[FormulaInput.cancellation](Liouville/PrefixBridge.lean) proves the remaining estimate for every fixed natural $D$,
$$
\sup_{|v|\le N^D}\left|\sum_{1\le n\le N}\lambda(n)\chi(n)n^{iv}\right|=o(N).
$$
This proof uses an elementary convolution argument. It does not assume a Halász theorem.

1. Put $f(n)=\lambda(n)\chi(n)n^{iv}$ and $g(n)=\chi(n)n^{iv}$. [PrefixConvolution](Liouville/PrefixConvolution.lean) proves
$$
\sum_{n\le N}f(n)\log n=\sum_{md\le N}f(m)\Lambda(d)f(d),
\qquad
\left|\sum_{md\le N}f(m)g(d)\right|\le N
$$
   for positive indices. The second inequality follows from [the divisor bound](Liouville/PrefixDivisors.lean) $|\sum_{m\mid n}\lambda(m)|\le1$. [PrefixLog](Liouville/PrefixLog.lean) bounds the cost of replacing $\log n$ by $\log N$ by $N$.
2. Given $\eta>0$, [Estimate.approx](Liouville/PrefixBridge.lean) chooses a bounded coefficient $b=b(v)$ so that
$$
\left|\sum_{d\le y}\big(\Lambda(d) f(d)+b g(d)\big)\right|\le\eta y
$$
   whenever $y$ exceeds a fixed threshold and $y\ge\log^{32}(2+|v|)$. Crucially, $b$ is independent of $y$. [PrefixPowers](Liouville/PrefixPowers.lean) uses the minus sign on primes and bounds the prime-power error. [PrefixSaving](Liouville/PrefixSaving.lean) applies FormulaInput at $x=y+1$.
3. For $|v|\ge8/\eta$ the main term is small enough to take $b=0$. For bounded frequencies [PrefixPeriod](Liouville/PrefixPeriod.lean) chooses $b$ with $b\sum_{n=1}^q\chi(n)=q\mathbf{1}_{\chi\ {\rm principal}}$, including the principal character at composite modulus. [PrefixLow](Liouville/PrefixLow.lean) establishes the estimate first at zero, then [summation by parts](Liouville/PrefixAbel.lean) makes it uniform on the fixed bounded range.
4. Take $M=\lceil(\log N)^{64}\rceil$. [PrefixError](Liouville/PrefixError.lean) bounds the weighted sum including the cost of removing the log weight. For sufficiently large $N$, uniformly for $|v|\le N^D$, this gives
$$
\log N\left|\sum_{n\le N}f(n)\right|
\le N\big(2+\eta(1+\log N)+3(1+\log M)^2\big).
$$
   The short inner sums use [a hyperbola count](Liouville/PrefixSmall.lean). [PrefixCutoff](Liouville/PrefixCutoff.lean) checks the limiting inequality and [PrefixCriterion](Liouville/PrefixCriterion.lean) supplies the polynomial frequency range.

## Earlier character endpoint

[disjunctive_of_dirichlet_catalogs](Liouville/DirichletBridge.lean) proves **Disjunctive number** assuming OddInput, Explicit.PsiEstimate, DirichletBounds.AllPsi, Mellin.PrefixInput and, for every $k\ge4$, DenseInput and eligible charts satisfying ChartInverse and LatticeSieveCatalogs. Some of the chart and catalog hypotheses still contain original mathematical work. No GRH library is linked.

### Two character estimates

Fix a positive modulus and a Dirichlet character $\chi$. Write $f_w(n)=\lambda(n)\chi(n)n^{iw}$. Both estimates below are hypotheses of this earlier theorem and follow from FormulaInput on the current route.

* [AllPsi](Liouville/DirichletPowers.lean) asks for $C_\chi>0$ such that for all sufficiently large real $x$, uniformly for real $w$,
$$
\left|\sum_{1\le n<x}\Lambda(n)\chi(n)n^{iw}\right|
\le \frac{2x}{1+|w|}+C_\chi x^{3/4}\log^3(x(2+|w|)).
$$
  The Lean sum includes the zero term with $\Lambda(0)=0$. [DirichletSaving](Liouville/DirichletSaving.lean) removes the prime powers and gets an $x^{7/8}$ error in the range $\log^{32}(2+|w|)\le x$. [DirichletBand](Liouville/DirichletBand.lean) uses Abel summation. Explicit.PsiEstimate supplies the lower bound for prime counts in [DirichletScale](Liouville/DirichletScale.lean).
* [PrefixInput](Liouville/MellinPrefix.lean) asks for $\sup_{|w|\le N^D}|\sum_{1\le n\le N} f_w(n)|=o(N)$ for each fixed natural $D$. The proof passes to the difference of two prefixes, checking the integer endpoints and the change in frequency range.

### How the two estimates imply Energy

For a complete prime band $Q$ in $[J,2J)$ write $\mu_Q=\sum_{p\in Q}1/p$, $M=\{m\ge1:X\le 2Jm,\ Jm\le4X\}$ and $F_A(w)=\sum_{n\in A}f_w(n)$. For fixed $u\in[0,1]$ take the indicator $K$ of $[-\log(1+uH/X),0]$ on the circle of circumference 32 with probability Haar measure. Use frequencies $w_k=v-\pi k/16$.

1. [MellinIntegral](Liouville/MellinIntegral.lean) compares the discrete squared relative sums with an integral by sampling disjoint cells between $\log((x+1/4)/X)$ and $\log((x+1/2)/X)$. The upper bound is $512X$ times the integral plus $512X|Q|^2$. [MellinProduct](Liouville/MellinProduct.lean) computes the integral exactly as
$$
\sum_{k\in\mathbb Z}|\widehat K(k)|^2 |F_Q(w_k)|^2|F_M(w_k)|^2.
$$
2. [MellinTruncate](Liouville/MellinTruncate.lean) bounds the tail beyond $|k|\le X^3$ by $256X^2|Q|^2/(X^3+1)$. The retained frequencies satisfy $|w_k|\le X^{D+4}$ eventually.
3. For any fixed $\delta>0$, the two character estimates give $|F_Q(w_k)|\le J\mu_Q(64/(1+|w_k|)+\delta)$ and $|F_M(w_k)|\le\delta X/J$ eventually on this range. The first term uses $|\widehat K(k)|\le H/X$ and [the shifted weight bound](Liouville/MellinWeights.lean).
4. The $\delta$ part of the prime estimate needs a separate mean square. [MellinOverlap](Liouville/MellinOverlap.lean) shows that two active indices at a common circle point satisfy $J|m-n|\le4H$, accounting for wraparound. [MellinCount](Liouville/MellinCount.lean) bounds their number by $5H/J$. Applying the same Parseval identity with the singleton factor $\{1\}$ gives $\sum_k|\widehat K(k)|^2|F_M(w_k)|^2\le(5H/J)^2$.
5. [MellinSplit](Liouville/MellinSplit.lean) bounds the retained sum by $(8\cdot64^2(2+16/\pi)^2+50)\delta^2(H\mu_Q)^2$. [MellinBridge](Liouville/MellinBridge.lean) chooses $\delta$ and [MellinEnergy](Liouville/MellinEnergy.lean) absorbs the sampling error using the band size restriction.

## Earlier energy endpoint

[disjunctive_of_energy_catalogs](Liouville/RelativeEnergy.lean) proves **Disjunctive number** assuming OddInput, Explicit.PsiEstimate, Characters.Energy and, for each order at least four, DenseInput and eligible charts with ChartInverse and LatticeSieveCatalogs. The general assertion remains conditional. No GRH library is linked.

### Relative windows in the bilinear sum

For the complete bands $Q$ and functions $f_v$ described below, write $\mu_Q=\sum_{p\in Q}1/p$. For fixed $u\in[0,1]$, let $h_x=\lfloor xuH/X\rfloor$. The **Energy** hypothesis at this earlier endpoint is
$$
\sum_{X\le x<2X}\left|\sum_{p\in Q}f_v(p)
\sum_{x/p<n\le (x+h_x)/p} f_v(n)\right|^2
=o(X(H\mu_Q)^2)
$$
uniformly in the allowed bands and frequencies. The estimate itself is open in Lean. It is a sharp relative-window variant of the analytic step in the draft.

Cauchy–Schwarz yields the corresponding first moment. [RelativeGrid](Liouville/RelativeGrid.lean) uses $j=\lfloor kX/x\rfloor$ and $u=j/k$ for a fixed positive integer $k$ to get $0\le H-h_x\le3H/k$ once $H\ge k$. [RelativeError](Liouville/RelativeError.lean) bounds the loss in each sum by $4H\mu_Q/k$ when $p\le H/k$ throughout the band. [RelativeLimit](Liouville/RelativeLimit.lean) checks this condition eventually from $p\le H^{1/4}$ and uses the estimate for only the $k+1$ grid values. This proves the implication to BandMean with the original additive windows.

## Earlier bilinear endpoint

[disjunctive_of_bilinear_catalogs](Liouville/CharacterBridge.lean) proves **Disjunctive number** assuming OddInput, Explicit.PsiEstimate, Characters.BandMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and LatticeSieveCatalogs. The original local lifting and geometric work included in those inputs remains substantial. No GRH library is linked.

### Two reductions of the short-interval twist estimate

[CharacterBridge](Liouville/CharacterBridge.lean) also gives a route through CharacterMean. Put $f_v(n)=\lambda(n)\chi(n)n^{iv}$ for a fixed Dirichlet character. CharacterMean asks for the average over $X\le t<2X$ of the absolute sum of $f_v$ on $(t,t+H]$ to be $o(H)$, uniformly for $|v|\le X^D$ at each fixed $D$ along the allowed scales.

* [CharacterOrthogonal](Liouville/CharacterOrthogonal.lean) uses Dirichlet character orthogonality to handle a unit residue. For a general residue $r$ modulo $q$, [CharacterDivide](Liouville/CharacterDivide.lean) takes out $d=\gcd(r,q)$. The remaining interval starts at $\lfloor t/d\rfloor$ and its length differs from $\lfloor H/d\rfloor$ by at most one. Each starting point occurs at most $d$ times. [CharacterScale](Liouville/CharacterScale.lean) controls the two dyadic ranges needed to cover them and doubles the allowed exponent for the twist. [CharacterResidue](Liouville/CharacterResidue.lean) recovers DyadicMean, including the phase and uniformity over residues.
* [CharacterBands](Liouville/CharacterBands.lean) proves CharacterMean assuming a uniform bilinear estimate. For fixed $0<a<1/4$ use complete dyadic prime bands $Q$ inside $(H^a,H^{1/4}]$. BandMean asks that
$$
\sum_{X\le t<2X}\left|\sum_{p\in Q} f_v(p)
\sum_{t/p<n\le(t+H)/p} f_v(n)\right|
=o\left(XH\sum_{p\in Q}\frac1p\right)
$$
uniformly in these bands and frequencies. [CharacterVariance](Liouville/CharacterVariance.lean) controls the error of inserting the prime-divisor count. With total reciprocal mass $\mu>60/\varepsilon^2$, the cost after normalization is at most $\varepsilon XH/2$. [CharacterSplit](Liouville/CharacterSplit.lean) factors the weighted sum using complete multiplicativity. The prime sum stays inside the absolute value in each band.

The current endpoint derives this bilinear estimate from FormulaInput via the character estimates above.

## Earlier explicit-formula endpoint

[disjunctive_of_explicit_catalogs](Liouville/ExplicitBridge.lean) proves **Disjunctive number** assuming OddInput, Explicit.PsiEstimate, DyadicMean and, for every order at least four, DenseInput and eligible charts with ChartInverse and LatticeSieveCatalogs. Several of the latter hypotheses still include original mathematical work. No GRH library is linked.

### One estimate supplies both prime inputs

[PsiEstimate](Liouville/TwistPsi.lean) assumes a constant $C>0$ such that for all sufficiently large real $x$, uniformly for all real $v$,
$$
\left|\sum_{1\le n<x}\Lambda(n)e^{iv\log n}
-\frac{x e^{iv\log x}}{1+iv}\right|
\le C x^{3/4}\log^3(x(2+|v|)).
$$
Lean uses the strict upper cutoff and includes a zero term at $n=0$. This is a mathematical hypothesis. A derivation from the Riemann hypothesis or a formalized explicit formula remains open.

* [TwistPowers](Liouville/TwistPowers.lean) groups higher prime powers by their smallest prime factor. Each base contributes at most $\log x$, for a total of at most $\sqrt{x}\log x$ even after twisting.
* [TwistSaving](Liouville/TwistSaving.lean) obtains the corresponding estimate for primes weighted by $\log p$, with error $x\,x^{-1/8}$ whenever $\log^{32}(2+|v|)\le x$. [TwistPNT](Liouville/TwistPNT.lean) specializes to $v=0$ and $x=n+1$ to obtain the ordinary prime number theorem.
* [TwistAbel](Liouville/TwistAbel.lean) and [TwistBand](Liouville/TwistBand.lean) remove the log weight by finite partial summation on $[P,2P)$. [TwistZero](Liouville/TwistZero.lean) obtains $P\le4\log P\,|Q|$ from the zero-frequency estimate. For each fixed $D$, [TwistRange](Liouville/TwistRange.lean) verifies that the admissible bands eventually contain the required frequency range in the estimate. Thus the normalized prime sum is bounded by $32((1+|v|)^{-1}+P^{-1/8})$ throughout that range.

## Earlier PNT endpoint

[disjunctive_of_pnt_catalogs](Liouville/MertensBridge.lean) proves **Disjunctive number** assuming OddInput, Mertens.PNT, Spectrum.PrimeTwists, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and LatticeSieveCatalogs. The prime number theorem is the usual $\vartheta(n)/n\to1$ for $\vartheta(n)=\sum_{p\le n}\log p$. Original geometric and analytic steps remain among the other assumptions.

### Mertens' second theorem is proved

[Mertens.mertens](Liouville/MertensLimit.lean) gives a real constant $c$ with
$$
\sum_{p\le x}\frac1p-\log\log x\longrightarrow c .
$$
It has no mathematical hypotheses. Older endpoints below take MertensInput as a parameter, which this proof supplies.

Write $W_n=\sum_{p\le n}(\log p)/p$, $R_n=\sum_{p\le n}1/p$ and $L_n=\log n$.
[Factorial estimates](Liouville/MertensFact.lean), [the primorial bound](Liouville/MertensUpper.lean) and [a telescoping remainder](Liouville/MertensLower.lean) give $-3\le W_n-L_n\le\log4$ for $n\ge1$. The lower bound uses
$$
\frac{\log p}{p(p-1)}\le\frac{\log(p-1)+2}{p-1}-\frac{\log p+2}{p}.
$$
[The convergence argument](Liouville/MertensStep.lean) uses $B_n=R_n-\log L_n-(W_n-L_n+4)/L_n$. For $n\ge2$ it proves
$$
0\le B_{n+1}-B_n\le 7(1/L_n-1/L_{n+1}).
$$
Thus $B_n$ increases and $B_n+7/L_n$ decreases. The correction tends to zero. The proof also controls the change in $\log\log x$ when passing to the floor.

### Two dyadic estimates from one PNT

[Mertens.PNT.inputs](Liouville/MertensPNT.lean) derives the two previous PrimeAsymptotics limits. Subtracting the theta sums gives the log weight on $(n,2n]$. Bounding each prime logarithm between $\log n$ and $\log n+\log2$ gives the count. For the von Mangoldt sum, [MertensPowers](Liouville/MertensPowers.lean) proves that two distinct powers of the same prime cannot both lie in this band. Mapping higher powers to their bases therefore bounds their total contribution by $\vartheta(\lfloor\sqrt{2n}\rfloor)\le\sqrt{2n}\log4$.

## Earlier lattice endpoint

[disjunctive_of_lattice_catalogs](Liouville/LatticeSieveBridge.lean) proves **Disjunctive number** assuming OddInput, PrimeAsymptotics, MertensInput, Spectrum.PrimeTwists, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and LatticeSieveCatalogs. These hypotheses include original geometric and analytic work still to be verified.

### Uniform period and finite labels

Fix a group $H$, a subgroup $\Gamma$ and a coordinate map $P:\mathbb Q^b\to H$. Assume that $P(x)^{-1}P(y)\in\Gamma$ exactly when each of a fixed list of rational polynomials in $(x,y)$ is integral. [Coordinates.periodic](Liouville/LatticeScale.lean) gives a positive integer $L$ for each fixed coordinate system and positive denominator $d$. Every path with coordinates in $d^{-1}\mathbb Z[t]$ at integer times satisfies
$$
x(n)^{-1}x(n+L)\in\Gamma\qquad(n\in\mathbb Z).
$$
The period is independent of the degrees and numerators. It need not be the least period. The proof does not require $\Gamma$ to be normal.

* [LatticeDen](Liouville/LatticeDen.lean) clears denominators for each multivariate polynomial. After rescaling by $1/d$, congruent integer inputs give values differing by an integer. [LatticeGrid](Liouville/LatticeGrid.lean) compares $(x,y)$ with $(x,x)$ and takes the product of the moduli.
* [LatticeWords](Liouville/LatticeWords.lean) records all numerator residues over $\mathbb Z/L\mathbb Z$. This gives at most $(L^b)^L$ labels. The representatives are defined by a lookup at the floor of the argument. Only their integer values are used, and the original paths remain unchanged.
* [LatticeImages](Liouville/LatticeImages.lean) shows that each possible two-coordinate image determines at most one graph automorphism. Given a list of $a$ possible images, [LatticeCharts](Liouville/LatticeCharts.lean) supplies the earlier geometry theorem with at most $a(L^b)^L$ joint labels.

**Open inputs** include the actual coordinate law and denominator control for the right corrections, uniform finite lists of pair images, tuple factorizations, comparison with the invariant model, and the construction of the graph and its lift. The earlier geometric, arithmetic and catalog requirements below describe the other outstanding work.

## Earlier geometric endpoint

[disjunctive_of_geometric_catalogs](Liouville/GeometricBridge.lean) proves **Disjunctive number** assuming OddInput, PrimeAsymptotics, MertensInput, Spectrum.PrimeTwists, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and GeometricCatalogs. All these inputs are explicit. This remains a conditional theorem with substantial original work among its hypotheses.

### Geometry of a tuple in the local sieve

For each tested tuple, the [chart](Liouville/LocalModels.lean) uses surjective homomorphisms $p_i:S\to H$ and a common path $u$ with factorizations $x_i=e_i(p_i\circ u)r_i$.

* [LocalGraphMap](Liouville/LocalGraphMap.lean) proves that equality of two kernels gives an automorphism $\phi$ with $p_j=\phi\circ p_i$. It also derives the path identity
$$
x_j=(e_j\phi(e_i)^{-1})\,\phi(x_i)\,(\phi(r_i)^{-1}r_j).
$$
* [LocalFibres](Liouville/LocalFibres.lean) treats vectors fixed under their own kernel and orthogonal to the fixed vectors of every kernel that acts nontrivially on their coordinate. Unequal kernels then force zero inner product in the ideal model. Comparison transfers this to the finite tuple with a specified error.
* [LocalPullback](Liouville/LocalPullback.lean) gives a sufficient criterion for this orthogonality. Under inner-product-preserving actions, surjectivity, intertwining and an adjoint identity, the adjoint takes a vector fixed by $\ker p_j$ to one fixed by $p_i(\ker p_j)$. Orthogonality on the coordinate space thus suffices.
* [LocalGeometry](Liouville/LocalGeometry.lean) chooses one label per related pair, even when different tuples give different witnesses. A label records an automorphism and a representative for the right correction modulo the lattice subgroup. This supplies the earlier Factors and Witness hypotheses and feeds the graph count.

**Open geometric inputs.** The argument assumes suitable factorizations, surjective projections, uniformly bounded left errors, a finite list of automorphisms and right representatives, and the implication from path relations to retained edges. The abstract group proof alone gives no rationality or finiteness. The analytic comparison, including its numerical margin, must still be realized using actual equidistribution, projection and correlation estimates. The abstract action lemma does not instantiate the Haar spaces. Exceptional cells, the tower lift, coordinate realization and other inputs listed below remain open.

## Earlier network endpoint

[disjunctive_of_network_catalogs](Liouville/NetworkBridge.lean) proves **Disjunctive number** assuming OddInput, PrimeAsymptotics, MertensInput, Spectrum.PrimeTwists, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and NetworkCatalogs. These are hypotheses on a Lean theorem. The catalog and graph hypotheses include original work still to be formalized. They should not be counted as established literature results.

### The finite part of the local large sieve

[LocalBessel](Liouville/LocalBessel.lean) works in any complex inner product space. Suppose $\|f\|^2\le a$, $\|g_i\|^2\le b$ and $|\langle f,g_i\rangle|\ge r\ge0$ for $n$ vectors. If $e\ge0$ and
$$
a n (b+n e)<(nr)^2,
$$
then some distinct pair has inner product of magnitude greater than $e$. The proof aligns complex phases and uses Cauchy–Schwarz.

[LocalPairs](Liouville/LocalPairs.lean) asks for such a test on each subset of size $k+1$ in a sufficiently populated cell. Vectors may depend on the subset. All unrelated distinct pairs must have inner products bounded by $e$. Consequently every such subset contains a related directed pair.

* [LocalCover](Liouville/LocalCover.lean) proves that if the maximum outdegree is $d$, the number $s$ of retained pairs in the cell satisfies $s\le k(2d+1)$. A vertex of indegree at most $d$ exists by double counting. Remove it and all its neighbors, then induct on $k$.
* [LocalClique](Liouville/LocalClique.lean) uses at most $m$ labels per source. For $s>k$ some source has at least $s/(3km)$ related targets sharing a label. [LocalFactors](Liouville/LocalFactors.lean) gives a sufficient group factorization for every ordered pair of these targets to be an edge. If $x=e u\gamma$ and $y=f u\delta$ with $\gamma,\delta$ in the lattice subgroup, then $x=(ef^{-1})y(\delta^{-1}\gamma)$.
* [LocalYield](Liouville/LocalYield.lean) counts these edges in the graph and obtains at least $s^2/(3km)^2$. The graph counts ordered pairs, including the diagonal. [NetworkBridge](Liouville/NetworkBridge.lean) passes the bound to the previous reductions.

**Still required** are the uniform analytic tests and label data in Witness, the exceptional-cell estimate, the tower lift and the graph and coordinate realizations. The test hypotheses encode the input needed from factorization and equidistribution in the local sieve. The group identity does not construct those factorizations.

### Analytic hypothesis on complete prime bands

[disjunctive_of_range_catalogs](Liouville/RangeBridge.lean) separates the analytic prime estimate from the graph. [PrimeTwists](Liouville/SpectrumRanges.lean) asks that for $Y,P\to\infty$, $P$ eventually at least every fixed power of $\log Y$, and $Q$ all primes in $[P,2P)$, each fixed $D$ admits $C,c>0$ such that eventually
$$
\frac{1}{|Q|}\left|\sum_{p\in Q}\exp(iv\log p)\right|
\le C\left(\frac{1}{1+|v|}+P^{-c}\right)
\quad (|v|\le 513(\pi/16)Y^{4D+1}).
$$
[SpectrumTwist](Liouville/SpectrumTwist.lean) samples this at $v=\pi k/16$. [SpectrumRanges](Liouville/SpectrumRanges.lean) verifies convergence of the resulting error. [SpectrumGrowth](Liouville/SpectrumGrowth.lean) and [SpectrumPackets](Liouville/SpectrumPackets.lean) show that complete bands selected from the original windows satisfy the growth conditions when $1\le Y\le X$. This supplies bands to NetworkStep. Constructing a compatible graph for them remains open.

## From prime sums to continuous mixing

The earlier conditional theorem [disjunctive_of_spectrum_catalogs](Liouville/SpectrumBridge.lean) assumes OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and SpectrumCatalogs. No GRH library is linked. SpectrumStep still requires constructing a graph sequence with local edge counts, compatible colors, a recorded overlap, a prime sum estimate and the lifted coordinate data.

[make_whole_seeds](Liouville/SpectrumSeeds.lean) provides the construction with a full dyadic band of primes $2^j\le p<2^{j+1}$ meeting the correlation threshold. Intersecting dyadic bands with $(H^a,H^b]$ can truncate the first and last bands. [whole_mass](Liouville/SpectrumBands.lean) keeps only complete bands inside the range. For $0<2a<b/2$ and sufficiently large $H$, their union contains every prime in $(H^{2a},H^{b/2}]$. MertensInput on this inner range gives the required reciprocal mass. Showing that the graph uses such a band with the required scale bounds remains part of the construction.

For the graph band $Q$, put $N=\lceil512(Y^D)^4 Y\rceil$. The [PrimeBound](Liouville/SpectrumWindow.lean) hypothesis is
$$
\left|\frac{1}{|Q|}\sum_{p\in Q}\exp(2\pi i k\log p/32)\right|
\le \frac{C}{1+|k|}+\varepsilon\qquad (k\in\mathbb Z,\ |k|\le N).
$$
[PrimeBound.mix](Liouville/SpectrumMix.lean) proves that for $U,V\subset[-10Y,10Y]$ each a union of at most $Y^D$ closed intervals, writing $a=|U|/Y$, $b=|V|/Y$,
$$
\frac{\sum_{p,q\in Q}|U\cap(V-Y\log(p/q))|}{|Q|^2 Y}
\le \frac{C^2}{4}ab+2\varepsilon^2\sqrt{ab}+\frac{1}{(Y^D)^2Y}.
$$
This is the normalized remainder needed by the graph argument. The draft states a smaller remainder.

* [Projection](Liouville/SpectrumProject.lean) onto a circle of circumference $32Y$ preserves length up to normalization. Each real overlap injects into the circle overlap, which suffices for an upper bound.
* [Parseval](Liouville/SpectrumParseval.lean) and [the multiplier identity](Liouville/SpectrumMultiplier.lean) give the circle correlation as a series weighted by squared prime amplitudes. The main term uses a summable majorant, and Cauchy–Schwarz bounds the error.
* [Half-period cancellation](Liouville/SpectrumCancel.lean) bounds the high frequencies using the length lost by translating each interval. [SpectrumBound](Liouville/SpectrumBound.lean) sums this tail. [SpectrumBridge](Liouville/SpectrumBridge.lean) passes the resulting bounds to the sieve endpoint.

## From correlated windows to prime pairs and overlaps

The earlier endpoint [disjunctive_of_sieve_catalogs](Liouville/SieveBridge.lean) is conditional on OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for every order at least four, DenseInput and eligible charts with ChartInverse and SieveCatalogs. The main new steps are the selection of a band from the original correlations and the passage from local edge counts to an overlap estimate for color classes.

### Prime selection

[make_seeds](Liouville/SieveSeeds.lean) starts with separated windows $(x,x+H]$, $X\le x<2X$, whose test rows have absolute value at most one and absolute Liouville correlation at least $\eta H$. Suppose there are $M$ windows with $MH>\delta X$. For every fixed $0<b\le1$ the theorem gives a fixed $0<a<b$ such that eventually a dyadic band $Q$ of primes in $(H^a,H^b]$ has more than $\eta M|Q|/16$ pairs $(x,p)$ satisfying
$$
\left|\sum_{x/p<n\le(x+H)/p}\lambda(n) f_x(pn-x-1)\right|>\frac{\eta H}{4p}.
$$
The dyadic bands are intersected with the indicated prime range. The sign disappears inside the absolute value because $\lambda(pn)=-\lambda(n)$.

For a finite prime set $P$, let $w(t)$ count its members dividing $t$ and $\mu=\sum_{p\in P}1/p$. [SieveMultiples](Liouville/SieveMultiples.lean) and [SieveVariance](Liouville/SieveVariance.lean) give the finite bound
$$
\sum_{1\le t\le Z}(w(t)-\mu)^2\le (Z+2|P|)\mu.
$$
The proof counts multiples of distinct prime products for the off-diagonal terms. With $Z=3X$ and $|P|\le X$, the sufficient condition $\mu>60/(\eta\delta)^2$ is verified by [SieveDivision](Liouville/SieveDivision.lean). [SieveMenu](Liouville/SieveMenu.lean) uses MertensInput to obtain limiting mass $\log b-\log a$. [SieveWindows](Liouville/SieveWindows.lean) controls the total error by disjointness. [SieveBand](Liouville/SieveBand.lean) and [SieveSelection](Liouville/SieveSelection.lean) perform the averaging and selection.

### Counting edges and measuring overlaps

Write $Y$ for the scaled length and $P$ for the lower endpoint of a prime band $Q\subset[P,2P]$. For one-separated positions $x\in[Y,2Y]$, [PrimeBuckets](Liouville/PrimeBuckets.lean) groups $(x,q)$ by $\lfloor100Px/q\rfloor$. There is at most one position per prime in a group. Two pairs $(x,q),(y,p)$ in the same group satisfy $|px-qy|\le P/25$. [BucketDensity](Liouville/BucketDensity.lean) assumes at least $\rho Y|Q|$ pairs, at most $\rho Y/4$ exceptional groups, and at least $\kappa |Q|^2$ edges from each other group with at least $\rho |Q|/804$ pairs. It proves a total edge count of at least $\rho\kappa Y|Q|^2/2$.

[ShiftGeometry](Liouville/ShiftGeometry.lean) and [ShiftGraph](Liouville/ShiftGraph.lean) pass to centers $Y\log(x/Y)$ and shifts $Y\log(p/q)$. The centers are separated by at least $1/2$ and each edge aligns its centers within $1/10$. Thus each edge contributes a closed interval of length $1/5$, disjoint from the other contributions for the same prime pair. [ShiftMeasure](Liouville/ShiftMeasure.lean) uses Lebesgue measure to obtain a normalized overlap sum at least $\rho\kappa/10$.

[ShiftIntervals](Liouville/ShiftIntervals.lean) bounds the complexity of the unions of colored cells. [ShiftPalette](Liouville/ShiftPalette.lean) bounds the number of compatible neighbors from finite lists of predicted integer coordinates with uniformly bounded errors. [ShiftMixing](Liouville/ShiftMixing.lean) and [ShiftSupply](Liouville/ShiftSupply.lean) sum the analytic errors and recover the hypotheses for the collision and interpolation argument.

### Remaining construction

**SieveStep** still asks for a compatible graph, mesh and lifted coordinate data from a sequence of cleaned windows. [LocalOutput](Liouville/SieveSupply.lean) requires the exceptional-group estimate and the local sieve's edge yield for the selected band. The graph must have color coverage and compatibility on shifted intersections, with the recorded overlap equal to the normalized Lebesgue overlap. The sieve endpoint assumes **ContinuousMix**. The spectrum endpoint derives it from **PrimeBound**. The existence of the local lift and its agreement with the original paths, the earlier arithmetic and geometric inputs and DyadicMean remain open. No GRH library is linked.

## Abelian Fourier reduction

The earlier endpoint [disjunctive_of_coordinate_catalogs](Liouville/WaveBridge.lean) assumes OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for every order at least four, DenseInput and eligible charts with ChartInverse and CoordinateCatalogs. **CoordinateStep** asks for a sequence of meshes with mixing estimates and either the nonabelian coordinate and exclusion data or a realization by abelian paths. Lean derives both the class-two obstruction and the conversion of abelian paths to common logarithmic frequencies from these inputs.

### Checked argument

[WaveTorus](Liouville/WaveTorus.lean) embeds the torus of angles into a product of planes by cosine and sine. Tietze extension gives a continuous real function on that ambient space. [WaveSum](Liouville/WaveSum.lean) proves closure of finite cosine sums under multiplication by the product identity. [WaveStone](Liouville/WaveStone.lean) proves that the algebra of continuous functions with such restrictions separates points. Stone–Weierstrass on a compact box gives a single uniform approximation with error at most $\eta/2$, where $\eta H$ is the lower bound on the original absolute correlation.

On a window starting after $x$, write $t_j=Y\log(x+1+j)+c_x$ and $a(t)=wt+d(t)$. The paths are in radians. The velocity $w$ is common to the selected color. The approximation uses waves $A\cos(\xi\cdot a+\theta)$. Each has a logarithmic frequency
$$
T=Y(\xi\cdot w).
$$
[WaveClock](Liouville/WaveClock.lean) and [WaveWindow](Liouville/WaveWindow.lean) control the error phase after subtracting $T\log(x+1+j)$. The initial clock has absolute value at most one and $YH\le X\le x$, so the clock stays in $[-2,2]$. A smooth correction can be added on each residue class. For phase Lipschitz constant $L$ and amplitude bound $U$, [WaveVariation](Liouville/WaveVariation.lean) obtains an endpoint plus total variation bound of $U+4UL$ by telescoping along the increasing clock.

[WaveRational](Liouville/WaveRational.lean) proves periodicity modulo a full turn of $2\pi P(n)/q$ for integral polynomials $P$. [WaveModes](Liouville/WaveModes.lean) expands each wave into two real tones per residue and permits an additional real periodic weight of absolute value at most one. The proof carries the entire finite sum through summation by parts. [WaveFrame](Liouville/WaveFrame.lean) converts more than $\tau Y$ selected windows into a cluster with density parameter $\tau/200$ when $X\le200YH$. [WaveExtraction](Liouville/WaveExtraction.lean) gives the correct subsequence quantifiers and polynomial frequency cutoff.

### What remains

[Coordinates](Liouville/WaveCoordinates.lean) requires the actual original correlations with a fixed continuous torus observable, separated starts, scale comparison, polynomial growth of the velocities and agreement of the sampled angles with the lifted path up to a smooth correction, a rational polynomial and whole turns. The local lifting and graph arguments must supply those data, along with the numerical mixing hypothesis and the nonabelian inputs when applicable. The analytic estimate DyadicMean and the earlier arithmetic and geometric inputs are still open. No GRH library is linked.

## Class-two obstruction

The earlier endpoint **disjunctive_of_class_two_catalogs** in [ClassTwoBridge](Liouville/ClassTwoBridge.lean) assumes OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and ClassTwoCatalogs.

[Read the finite proof](ClassTwo.md). The argument uses rational approximation and a length count in place of the draft’s compactness and weak convergence step. **Fields.obstruction** proves that a fixed nonzero integer character has uniformly bounded oscillation on a positive proportion of windows along a subsequence, on every fixed enlargement. **Nonabelian.impossible** combines this with the pullback and horizontal exclusion. **FlatFields.tracks** gives the common linear term with a Lipschitz remainder in the abelian case.

ClassTwoStep still requires the local lift, the mixing and overlap estimates, and the realization of the coordinate hypotheses. In the nonabelian case these include an integral scalar commutator form, normalized derivative errors on the entire closed cells, polynomial and differentiability data, velocity shared by color, comparison with the original polynomial paths and horizontal exclusion. The coordinate theorem above supplies the abelian conversion assuming the stated realization. The geometric and arithmetic inputs described below remain open. No GRH formalization is imported.

## From mixing estimates to polynomial control

The earlier conditional endpoint **disjunctive_of_lift_catalogs** is in [CollisionBridge](Liouville/CollisionBridge.lean). Its inputs are OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for each order at least four, DenseInput and eligible charts with ChartInverse and LiftCatalogs. It uses the earlier mode theorem below.

The main new theorem is **Mesh.MixingSequence.propagate** in [CollisionMesh](Liouville/CollisionMesh.lean). Given the numerical mixing estimates, a symmetric bounded-degree color relation, enough edge overlap and the occupied lengths of disjoint cells, it produces a common color and a positive proportion of windows at each sufficiently large scale. In these windows any fixed-degree polynomial in the rescaled exponential coordinate bounded at the selected cell endpoints has uniform value and Lipschitz bounds on each fixed enlargement. The color and windows are chosen before the degree and enlargement.

* [ColorMass](Liouville/ColorMass.lean) sums over ordered compatible pairs. For nonnegative normalized masses of sum at most one and degree at most $d$, the sum of $\sqrt{m_vm_w}$ over pairs is at most $d$. If every mass is at most $2\tau$, the sum of $m_vm_w$ is at most $2d\tau$.
* [ColorWindows](Liouville/ColorWindows.lean) and [ColorEdges](Liouville/ColorEdges.lean) take $\tau=c/(4Kd)$ when the normalized overlap is at least $c$ and the main term in the mixing estimate is $Km_vm_w$. As the two aggregate errors tend to zero, some color has mass greater than $2\tau$. With at most $Y$ windows and occupied lengths at most one, more than $\tau Y$ windows have occupied length greater than $\tau$ for that color. The parameter $Y$ can be a real upper bound on the count, with constants adjusted in the estimates.
* [CollisionPacking](Liouville/CollisionPacking.lean) selects $n+1$ points separated by $r=\tau/(2(n+1))$ once all cells have width at most $r$. [CollisionInterpolation](Liouville/CollisionInterpolation.lean) divides off one linear factor at a time and bounds the resulting polynomial and its differences. [CollisionScale](Liouville/CollisionScale.lean) proves the distortion of $Y(\exp(t/Y)-1)$ on $[-R,R]$ lies between $1/2$ and $2$ for $Y\ge 2R>0$.

**Open hypotheses.** LiftStep still requires constructing the mesh, including the local lift, assigning the normalized derivatives to colors and supplying the continuous mixing estimates. The graph argument above now proves the no-double-counting inequalities. It also requires deriving the shared modes from propagation for that construction. The class-two theorem above handles the nonabelian obstruction given coordinate data. The abelian Fourier step is now derived from coordinate data. The abstract mesh records lengths and numerical overlaps. It does not construct a Lie group, identify the colors with derivatives or prove the analytic mixing theorem. The other inputs to the earlier mode theorem remain open as well.

## Part II and fixed twists

The earlier theorem **disjunctive_of_mode_catalogs** in [ModeBridge](Liouville/ModeBridge.lean) takes OddInput, PrimeAsymptotics, MertensInput, DyadicMean and, for every $k\ge4$, DenseInput and eligible charts satisfying ChartInverse and ModeCatalogs. It derives the ShortIntervals clause of the earlier catalog theorem from the following inputs.

* [DyadicMean](Liouville/DyadicMean.lean) asks for $o(XH)$ for the sum over integer starts $X\le x<2X$ of absolute window sums of $\lambda(t)1_{t\equiv a\pmod q}\cos(T\log t+\theta)$, where $x<t\le x+H$. The modulus and exponent are fixed, and the bound is uniform in the residue, phase and $|T|\le X^D$. The scales satisfy $X,H\to\infty$, $\log H=o(\log X)$ and $\log\log X=o(\log H)$. This analytic bound is open here. No GRH library is linked.
* ChartCover requires finite uniform approximations by compact chart families. Each fixed observable must belong to a system graded by dimension, with bounded periodic rows at level zero.
* [Tower and Extraction](Liouville/ModeInduction.lean) require a structural implication in positive dimension given the lower dimensional bounds. After countably many rare exceptional tests are excluded along a sequence of separated sets with large correlations, there must frequently be a positive density of separated windows with correlated rows approximable by finitely many common logarithmic frequencies. The frequencies may change with the scale. The number of frequencies, modulus, variation bound and positive thresholds must remain fixed. The resulting windows need not be the original ones. The later reductions above derive this implication given the graph, mixing and coordinate inputs.

### Checked steps

[SeparatedWindows](Liouville/SeparatedWindows.lean) partitions starts by residue modulo $100H$. [FewShort](Liouville/FewShort.lean) bounds the average supremum using the exceptional count. [FewCover](Liouville/FewCover.lean) passes through finite uniform covers and observable nets. [CleanWindows](Liouville/CleanWindows.lean) removes a finite list of rare tests at a cost of at most half the density threshold. The diagonal choice in ModeInduction avoids tests numbered zero through $n$ at stage $n$. [PeriodicBase](Liouville/PeriodicBase.lean) uses frequency zero on each residue to settle the base case assuming DyadicMean.

For a bounded sequence $u$, [PrefixSmooth](Liouville/PrefixSmooth.lean) and [AbelWindow](Liouville/AbelWindow.lean) bound a weighted sum on a window by
$$
\frac{C}{M}\left(\sum_{i=0}^{H-1}\left|\sum_{t=x+i+1}^{x+i+M}u(t)\right|+2M^2\right),
$$
where $C$ bounds the absolute endpoint plus total variation of the weight. [TwistWindow](Liouville/TwistWindow.lean) allows separate weights on each window. For $L$ terms and correlation threshold $\eta H$, [TwistSparse](Liouville/TwistSparse.lean) takes $M=\lfloor H/k\rfloor$ with $8CL\le k\eta$. The approximation costs at most $\eta H/2$ and the boundary errors cost at most $\eta H/4$. Disjointness lets the remaining sums be bounded by two dyadic means. [ScaleTransfer](Liouville/ScaleTransfer.lean) verifies the scale changes. [TwistMean](Liouville/TwistMean.lean) rules out the extracted windows under this analytic hypothesis.

## From individual assignments to prime averages

The earlier catalog theorem takes OddInput, PrimeAsymptotics and MertensInput. For each $k\ge4$ it also needs DenseInput and a choice of eligible charts supporting both ChartInverse and **CatalogTheorems**. For every eligible orbit class and finite table depth, CatalogTheorems asks for a catalog $D$ and an order $d$ with the following properties.

* [Compatible](Liouville/CatalogForecast.lean) requires product closure, inclusion of the table family, positive order, the interval inverse estimate and the direct estimates for smoothed cuts.
* [AmbientLaw](Liouville/AmbientBridge.lean) is needed at orders $d$ and zero. These give sampling for cube products and one-dimensional tests respectively.
* [ShortIntervals](Liouville/ShortIntervals.lean) is needed for each fixed family in the catalog. This is the analytic target of Part II.

The proof picks the band exponent using [reindex_choice](Liouville/ReindexRoom.lean). **ReturnPlan, SampleReturns and the prime-dilation comparisons are now derived**. The concrete geometric and analytic inputs above remain open. The audit checks the implication with its hypotheses in the theorem type. Earlier endpoints below document intermediate results and may assume statements now derived on the main route.

### Prime comparisons and terminal estimates

[ReturnCatalog](Liouville/ReturnCatalog.lean) constructs the tile schemes and proves the uniform inverse and patching clauses of NestedLaw. Write $Q=L_{2a}$, $H_i=L_b Q^i$ and $L_c=\max(1,\lfloor(\log x)^c\rfloor)$. At return index $i$ take $W=H_{2i+5}$ and stop at the first multiplier $s\ge Q^{2i}$. [ReturnStop](Liouville/ReturnStop.lean) proves that each prime in the band is at least $Q$ and the upper cutoff is eventually at most $Q^5$. Thus $sL_b\le W\le sH_5$ at the stopping point. [ReturnLength](Liouville/ReturnLength.lean) proves the earlier boxes are large enough for the required sampling bounds.

[ReturnRows](Liouville/ReturnRows.lean) treats an arbitrary real formula representing a bounded sample on base tiles. The original probe has the finer description given by its construction at the specified depth. [PieceSamples](Liouville/PieceSamples.lean) uses these facts for the same fitted test and the same sequence of final approximations.

* [LogDivision](Liouville/LogDivision.lean) bounds the harmonic endpoint error for a dilation $r$ by $4\log r$ divided by the window mass. [ReturnTrace](Liouville/ReturnTrace.lean) expresses the correlation up to a controlled error as a weighted sum over full tiles. The estimate is uniform for $1\le r\le W$. [ReturnNarrow](Liouville/ReturnNarrow.lean) checks the two required smallness bounds for the nested widths.
* [LineTrace](Liouville/LineTrace.lean) writes the difference of the two restricted sums using $p\mathbf{1}_{p\mid n}-1$. [LineSegments](Liouville/LineSegments.lean), [LineBox](Liouville/LineBox.lean), [LineSplit](Liouville/LineSplit.lean) and [LineWeight](Liouville/LineWeight.lean) split into padded base intervals and prove an exact box identity with total absolute weight times length at most three.
* [ReturnNorm](Liouville/ReturnNorm.lean) identifies the initial statistic exactly. [CubeTrace](Liouville/CubeTrace.lean), [CubeResidue](Liouville/CubeResidue.lean) and [CubeReturnBox](Liouville/CubeReturnBox.lean) reindex the cube difference on the frame of multiples of $r$. Divisibility by $rp$ becomes one congruence per coordinate after factoring out $r$. This works when $p$ divides $r$ too. [CubeReturnSize](Liouville/CubeReturnSize.lean), [CubeReturnRatio](Liouville/CubeReturnRatio.lean) and [CubePieces](Liouville/CubePieces.lean) handle rounding, normalization and the weights of the boxes.
* [ReturnBudget](Liouville/ReturnBudget.lean) lets every box have its own exceptional primes. The total cost is bounded by the maximum reciprocal prime weight times the uniform exceptional count and a bound for the sum of the weighted box volumes. [ReturnComparison](Liouville/ReturnComparison.lean) combines the two expansions.
* [ReturnDirect](Liouville/ReturnDirect.lean) applies the smooth direct estimate across a single cut. [ReturnEnd](Liouville/ReturnEnd.lean) and [ReturnBottom](Liouville/ReturnBottom.lean) prove the terminal estimate with a constant independent of the return index and fit complexity. [ReturnLocal](Liouville/ReturnLocal.lean) and [BlockModel](Liouville/BlockModel.lean) assemble the data for ReturnPlan.move.

### Finite fitting and the return to short intervals

[PlanBridge](Liouville/PlanBridge.lean) uses [SamplePlan](Liouville/SamplePlan.lean) to derive SampleReturns from a [ReturnPlan](Liouville/ReturnPlan.lean) for each sequence of sample indices. This route replaces the projection step in the draft with a finite clipped fit. The data for the plan are independent of the fixed vector and the sequence realizing it.

* [ReturnFit](Liouville/ReturnFit.lean) fits the Liouville signs against the inverse theorem tests together with a single bounded probe. The residual has small tile cube moment and small correlation with the probe. For a fit $f$ and moment order $m$, stability bounds the moment of $f$ by $2^m$ times the sum of the moments of the signs and the residual. If both are at most $u^m$, the root is at most $4u$.
* [ReturnPair](Liouville/ReturnPair.lean) chooses a sufficiently accurate approximation from index $j\ge a$ for the return at scale $a$. [ReturnProbe](Liouville/ReturnProbe.lean) proves that the underlying generator array and the representative selected by the Hilbert space construction have vanishing harmonic mean-square distance. The probe can therefore be the underlying generator array. The resulting test preserves the starting correlation to within $1/(a+1)$.
* [ShortIntervals](Liouville/ShortIntervals.lean) states the remaining analytic hypothesis for an orbit family. For sliding length $B$ it uses the supremum over that family of the absolute normalized sign correlation on $[n,n+B)$. The average over $Y<n\le 2Y$ must tend to zero along every sequence with $Y,B\to\infty$, $\log B/\log Y\to0$ and $\log\log Y/\log B\to0$. The file proves a uniform threshold formulation from this sequential hypothesis.
* [ReturnDyadic](Liouville/ReturnDyadic.lean) bounds the harmonic average by four times the dyadic bound, including the final incomplete interval. [ReturnEdge](Liouville/ReturnEdge.lean) counts the origins crossing a tile boundary. [ReturnSliding](Liouville/ReturnSliding.lean) uses shifts and bounds the harmonic correlation by $8e$ when the dyadic bound, relative sliding length and tile endpoint cost are each at most $e$.
* [WidthLogs](Liouville/WidthLogs.lean), [WidthRoom](Liouville/WidthRoom.lean) and [NestedLaw](Liouville/NestedLaw.lean) take sliding length $H_i$ on tiles of width $H_{i+1}$ for the nested widths below. The logarithmic estimates hold uniformly for $x\le Y<x^2$, first for sufficiently large $i$ and then for sufficiently large $x$ at that fixed $i$. [SlidingLaw](Liouville/SlidingLaw.lean) and [ReturnScale](Liouville/ReturnScale.lean) combine the short-interval hypothesis with uniform inverse and patching hypotheses to produce a single bound tending to zero for the local cube roots of the signs.

### Nested widths and assignments

[NestedWidths](Liouville/NestedWidths.lean) uses $H_i=L_b L_{2a}^i$ with $L_c=\max(1,\lfloor(\log x)^c\rfloor)$. Every earlier width divides every later one. For a band prime $p$ one eventually has $H_{i+1}\le pH_i$. [CatalogFormula](Liouville/CatalogFormula.lean), [AlignedAtoms](Liouville/AlignedAtoms.lean) and [CatalogForecast](Liouville/CatalogForecast.lean) track how each test was generated and prove alignment from product closure and seed inclusion. Compatible also requires direct and inverse estimates for the catalog.

[CubeAssignment](Liouville/CubeAssignment.lean) expands the difference between the restricted and full cube averages. At each of $m=2^d$ vertices choose the comparison term or a prime from the lifting group $u$. Write $W(f)$ for the product of $1/q$ over the **distinct** primes chosen by assignment $f$. [DistinctWeights](Liouville/DistinctWeights.lean) proves
$$
 \sum_f W(f) \le (m+1+Z_x)^m.
$$
A repeated prime costs no additional reciprocal factor. The induction charges at most $m$ for previously used choices at the next vertex.

### From the original layers to all character kernels

[AmbientBridge](Liouville/AmbientBridge.lean) asks for a common group and filtration representing each pair of catalog families. [VertexSystem](Liouville/VertexSystem.lean) forms the product over cube vertices and verifies polynomiality after substitution of the additive vertex forms. Two explicit inputs remain on this product.

* [BaseLayers](Liouville/BaseLayers.lean) asks for injective logarithm coordinates in a finite dimensional real vector space, a filtration starting at the full group and terminating at the identity, and lattice logarithms spanning each original layer. For two such lattice logarithms, every integral linear combination must have a nonzero real multiple which is again a lattice logarithm in the layer. The one-parameter groups must stay in the layer, be linear in logarithm coordinates, and satisfy the stated uniform test bound on compact translates.
* [LocalLeibman](Liouville/CharacterMenu.lean) asks for an equal-side quantitative Leibman implication on every embedded rational subgroup with the restricted filtration and compactly translated tests. A deviation from a fixed mean must give one of finitely many nonzero integral characters with controlled nonconstant binomial coefficients. Matching this formulation to the quantitative theorem, including uniformity over the tests, remains open.

[LatticeSpan](Liouville/LatticeSpan.lean) propagates the spanning property through every successive character kernel. If $L(v)\ne0$ for a lattice logarithm $v$, the map
$$
 u\longmapsto L(v)u-L(u)v
$$
sends each lattice generator to a vector with a nonzero multiple in the new lattice logarithms. It acts by the nonzero scalar $L(v)$ on the kernel. If $L$ vanishes on all generators, they already belong to the kernel. The same linear equations preserve the one-parameter groups. [RationalAxis](Liouville/RationalAxis.lean) normalizes a flow through a lattice witness at the last active layer, producing a direction with positive integral period. [CharacterMenu](Liouville/CharacterMenu.lean) takes a common period over the finite list.

[NewtonBox](Liouville/NewtonBox.lean), [NewtonDegree](Liouville/NewtonDegree.lean) and [DifferenceDegree](Liouville/DifferenceDegree.lean) relate iterated differences to polynomial expansions. [FilteredPaths](Liouville/FilteredPaths.lean) uses this to verify the path conditions. [EqualSide](Liouville/EqualSide.lean) applies the equal-side estimate to progression restrictions. [DegreeSplit](Liouville/DegreeSplit.lean) restricts the smooth and integral parts to the active degree of each character.

[KernelLift](Liouville/KernelLift.lean) constructs FiberModel. The lower paths take values in the actual kernel. The lower tests are restrictions of translated tests. Whole periods are absorbed by conjugating the path and using right lattice invariance. [AmbientKernel](Liouville/AmbientKernel.lean) tracks the restricted lattice, filtration and compact set of translations. [RankInduction](Liouville/RankInduction.lean) closes the recursion because the span of the logarithm image strictly decreases at each cut. [FilteredLaw](Liouville/FilteredLaw.lean) then gives PlainLaw and hence the segment and cell estimates.

### Earlier route from geometric descent to sampling

The earlier route derives the cell discrepancy bound from [GeometryLaw](Liouville/GeometryLaw.lean). For each pair of orbit families the tests are
$$
 F(n)=\prod_{A\subseteq\{1,\ldots,d\}} W_A\left(n_0+\sum_{i\in A}n_i\right),
$$
where each $W_A$ comes from one of the two families. The hypothesis requires a finite descent for these products. [FiberGeometry](Liouville/FiberGeometry.lean) states the exact conditions in Geometry.

* At depth zero all tests are constant and bounded by one.
* At positive depth the tests are bounded by one. For each tolerance, CharacterInput asks for a uniform list of candidate characters and the quantitative Leibman implication for the full and sampled boxes. Its coefficient normalization uses the project's multibinomial basis and clearing factor. This is where a theorem about actual nilmanifolds must be instantiated.
* After a character splits into an integral polynomial and a smooth polynomial, FiberModel asks for a test $G$ from a lower-depth family for each base point $y$. For points $x$ with the same integral polynomial residue modulo the fixed period, it requires $|F(x)-G(x)|\le C|B(x)-B(y)|$, where $B$ is the smooth polynomial. The lower family must be closed under positive-step progressions. The ambient route above supplies this construction under its group hypotheses.

[CharacterStep](Liouville/CharacterStep.lean) forms the set of primes with at least one offending residue. It applies the existing repeated-character and polynomial argument to this actual set. Either the count is bounded or Lean obtains a character split. [FiberGeometry](Liouville/FiberGeometry.lean) then proves the freezing estimate from periodicity and polynomial variation. [PeriodBlocks](Liouville/PeriodBlocks.lean), [FreezePieces](Liouville/FreezePieces.lean) and [FreezeUniform](Liouville/FreezeUniform.lean) subdivide, pass to congruence classes of the fixed period, bound approximation errors and collect the exceptions. Primes no larger than the period may all be discarded.

[SamplingInduction](Liouville/SamplingInduction.lean) proves the resulting bound by induction on the supplied depth. For $N\ge RY^2$ all but a bounded number of primes $p\le Y$ satisfy
$$
 \left|\sum_{n\in[0,N)^{d+1}}(p^{d+1}1_{n\equiv t\pmod p}-1)F(n)\right|
 \le \delta N^{d+1}
$$
for every shift $t$. [GridCounts](Liouville/GridCounts.lean) and [GridNormalization](Liouville/GridNormalization.lean) control rounding in the conversion from normalized means. [OrbitSampling](Liouville/OrbitSampling.lean) also provides a separate route assuming the normalized sampling lemma directly.

### Removing cuts and reindexing cells

[BoxBlocks](Liouville/BoxBlocks.lean) gives the exact subdivision with padding. [BlockCuts](Liouville/BlockCuts.lean) and [BlockOrbits](Liouville/BlockOrbits.lean) count blocks meeting the endpoints and middle cuts of the vertex factors. With $K$ blocks per axis at most
$$
 (d+1+3\cdot 2^d(d+2))K^d
$$
blocks need the crude estimate. For each cut one fixes all coordinates except the first, which enters every vertex form with coefficient one. The remaining blocks carry uncut products by progression closure. [BlockMass](Liouville/BlockMass.lean), [BlockBudget](Liouville/BlockBudget.lean) and [PlainLaw](Liouville/PlainLaw.lean) bound the error and sum over blocks. The subdivision count is fixed before the box size grows.

[CellCoordinates](Liouville/CellCoordinates.lean), [CellPacking](Liouville/CellPacking.lean) and [CellReindex](Liouville/CellReindex.lean) parametrize the residue cell by a box of side $\lfloor 2T/M\rfloor+2$ with a validity condition on each vertex. A prime coprime to $M$ imposes one residue vector on the reindexed coordinates. [OrbitSegments](Liouville/OrbitSegments.lean) and [SegmentProduct](Liouville/SegmentProduct.lean) absorb all validity conditions into the vertex factors. Each factor vanishes outside an interval and follows at most two scaled orbit sequences inside. [SegmentLaw](Liouville/SegmentLaw.lean) now proves the following estimate from the cut-product bound. The recursive exception certificate in [Exceptions](Liouville/Exceptions.lean) accepts a direct cardinality proof at a positive-depth node, as well as a character-based reduction.

### The estimate on one residue class

Fix a tile of length $T=H_{i+1}$, a vertex assignment $f$, and the product $M$ of its distinct primes. In the full tile take all valid integer cubes whose physical origin and signed directions have specified residues modulo $M$. Denote this set by $C$ and the product of the assigned vertex factors by $V_f$. For a sampling prime $p$ write $G_p$ for the condition that the physical origin and all directions are multiples of $p$. The estimate in [CellLaw](Liouville/CellLaw.lean) is
$$
 \left|\sum_{c\in C}\bigl(p^{d+1}1_{G_p}(c)-1\bigr)V_f(c)\right|
 \le \varepsilon(T/M)^{d+1}
$$
outside a set with a Subgrid.Reduction certificate. The certificate parameters must be uniform for fixed test parameters and tolerance. Its exceptional set may depend on the tile, assignment and residues. The reduction above supplies this estimate under GeometryLaw.

[PhysicalGrid](Liouville/PhysicalGrid.lean) proves the bijection between cubes in the restricted interval and full cubes satisfying $G_p$. [PhysicalSum](Liouville/PhysicalSum.lean) transports the vertex products and the direction residues. Its select_origin theorem selects one origin residue for each direction residue simultaneously for all sampling primes. In the absence of nonzero terms any origin residue works.

[ReindexRoom](Liouville/ReindexRoom.lean) proves that the numerical scale inequalities admit a positive $a$ for every $b>0$ and fixed $d$. For any fixed integers $K>0$ and $R$, eventually $\lfloor\lfloor T/M\rfloor/K\rfloor\ge RY^2$ uniformly over assignments, with $Y$ the integer prime cap. CellLaw may assume this size inequality. Choosing $a$ also has to be compatible with the analytic estimates.

### Comparing cube counts

For the number $N_d(T)$ of integer cubes on a length-$T$ interval, [CubeRatio](Liouville/CubeRatio.lean) proves that for every $0<\delta\le1/2$ eventually
$$
 |p^{d+1}N_d(L)-N_d(T)|\le 2\delta N_d(T)
$$
uniformly over the tiles and band primes, where $L$ is the exact count of multiples of $p$ in the tile. [CubeInterior](Liouville/CubeInterior.lean) bounds losses at the lower edge by counting cubes with a vertex in a short strip. [CubeRounding](Liouville/CubeRounding.lean) gives injections in both directions after discarding those edge cubes. It retains all $d+1$ remainders when dividing by $p$. [RawSlice](Liouville/RawSlice.lean) and [RawLaw](Liouville/RawLaw.lean) use this count estimate and the absolute slice bound to pass from unnormalized sums to the two separately normalized averages. This avoids assuming a lattice point asymptotic.

### Direction residues and the earlier comparison theorem

[DirectionSlice](Liouville/DirectionSlice.lean) splits each assignment by the $d$ direction residues modulo $M=1/W(f)$. A step $h$ on a grid of stride $r$ has physical residue $rh\bmod M$. This convention matches full and restricted cubes. [PhysicalResidue](Liouville/PhysicalResidue.lean) proves that any two nonzero terms in the same slice have congruent physical origins, even for different strides and interval lengths. For each assigned prime $q$, one assigned vertex gives the congruence modulo $q$. Multiplying the distinct primes gives it modulo $M$. The theorem divided_site proves the exact affine formula for the quotient at an assigned vertex using integer remainders and quotients of the origin and signed steps.

[SliceCount](Liouville/SliceCount.lean) encodes each nonzero term by the quotient of the start and the quotients of the shifted directions. Coprimality recovers the directions from the residues and the quotients. For $M\le L$ this bounds the support by
$$
 (\lfloor 2L/M\rfloor+1)^d(\lfloor L/M\rfloor+1).
$$
[SliceBound](Liouville/SliceBound.lean) obtains the absolute error bound below with $W(f)$ replaced by $W(f)/M^d$. Summing over the $M^d$ direction vectors recovers the original weight exactly.

The earlier [DirectionSliceBridge](Liouville/DirectionSliceBridge.lean) uses [SliceLaw](Liouville/SliceLaw.lean), which requires a discrepancy estimate of at most $\eta W(f)/M^d$ per slice away from a certified exceptional set. [SliceEstimate](Liouville/SliceEstimate.lean) allows the exceptional set to depend on the tile, assignment **and direction residue**. This avoids requiring one exceptional set common to every residue vector. The earlier [RegularBridge](Liouville/RegularBridge.lean) route accepts an estimate on whole assignments. The geometry route derives SliceLaw from the cell comparison and the cube normalization estimates.

### Controlling exceptional primes

[CubeSpacing](Liouville/CubeSpacing.lean) counts cubes satisfying the assigned divisibility constraints. For fixed directions the difference between two starting points equals the difference at each vertex. A prime assigned at that vertex divides this difference because the stride is coprime to it. Thus the starting points occupy at most one residue class modulo $M=1/W(f)$. Encoding a cube by its directions and the quotient of its start by $M$ gives an injection. For $M\le L$ the resulting density among length-$L$ cubes is at most
$$
 2\cdot 3^d(d+1)^{d+1}/M.
$$
[AssignmentSupport](Liouville/AssignmentSupport.lean) applies this argument to the nonzero summands in both cube averages. When every vertex factor has magnitude at most $K$, it proves
$$
 |\Delta_{f,p}|\le 4\cdot 3^d(d+1)^{d+1}K^{2^d}W(f).
$$
[AssignmentRoom](Liouville/AssignmentRoom.lean) proves that $Mp\le H_{i+1}$ under the scale condition above for sufficiently large $x$, so even the restricted interval has length at least $M$. It bounds the factors using the orbit families and MertensInput. Consequently RegularLaw only asks for $|\Delta_{f,p}|\le\eta W(f)$ outside a certified exceptional set. Lean derives AssignmentLaw, including its bound on that set.

### Summing the estimates

[AssignmentLaw](Liouville/AssignmentLaw.lean) asks for $|\Delta_{f,p}|\le W(f)(\eta+C\,1_{p\in E_f})$ for each tile and assignment, with a Subgrid.Reduction certificate for each exceptional set. The constants may depend on the accuracy and fixed test parameters. [AssignmentEstimate](Liouville/AssignmentEstimate.lean) first charges each exceptional set against its own assignment weight. If the certificates give a common count bound $R$ and each prime has normalized weight at most $P$, the resulting error is at most
$$
 (m+1+Z_x)^m(\eta+CRP).
$$
The sets may vary across assignments. Taking their union could lose control as the number of primes grows. Lean chooses $\eta$ first, then uses $Z_x\to\log 2$ and $P\to0$ under MertensInput to obtain the desired tolerance.

## Prime multiples on a tile

The earlier smooth endpoint takes OddInput, PrimeAsymptotics, MertensInput and, for each $k\ge4$, DenseInput, ChartInverse and **SmoothInput** for the same eligible charts. This route constructs the energy and response fields of the earlier interval endpoint. The separate return data and the comparison of cube averages on subgrids remain genuine hypotheses.

For each complete tile $J$ of length $T$, write $\mu_J$ for $T$ times the smallest harmonic weight of a site in the tile, normalized by the window mass. In the second prime group use weights $w_p=1/(pZ_X)$, where $Z_X$ is the reciprocal mass of the entire band. For the residual $f$ and source $g$, Lean uses
$$
 E_{J,p}=\frac pT\sum_{n\in J,\ p\mid n} f(n)^2,\qquad
 R_{J,p}=\frac pT\sum_{n\in J,\ p\mid n} f(n)g(n/p).
$$
[GridWeights](Liouville/GridWeights.lean) and [GridTotals](Liouville/GridTotals.lean) sum the prime weights exactly. The energy becomes a tile average of $f^2$ times the absolute lift of the constant one function. The signed response becomes the negative of the tile pairing against the second group lift.

[TileGap](Liouville/TileGap.lean) and [EdgeMass](Liouville/EdgeMass.lean) estimate the positive difference between the harmonic mean and the weighted tile mean. At most $2T$ sites are omitted at the edges. If $T\le(X+1)e$, the mass of this difference is at most $5e$. Applying positivity to $(R-z)^2$ controls the error for an unbounded signal $z$ with bounded second moment. [GridBudget](Liouville/GridBudget.lean) uses the residual moment of order $q=2\cdot2^d\ge4$ and moments of the prime lifts to bound both the total energy and the second moment of the product. The bound is independent of the rational approximant and projection tolerance.

[StrideTrace](Liouville/StrideTrace.lean) reindexes the multiples of $p$ exactly. Their count is $L=\lfloor(b+T)/p\rfloor-\lfloor b/p\rfloor$ for $J=(b,b+T]$. The factor multiplying the ordinary interval correlation is $pL/T\le2$ for $p\le T$. [StrideDirect](Liouville/StrideDirect.lean), [PrimeGrid](Liouville/PrimeGrid.lean) and [PrimeWindows](Liouville/PrimeWindows.lean) construct the grid using the actual interval Gowers norm of this restricted row. [StrideBridge](Liouville/StrideBridge.lean) asks for the direct estimate and the comparison on these explicit rows.

### Sharp cuts and outstanding work

The direct estimate for a test crossing a tile boundary allows an error proportional to $\varepsilon(1+\mathbb E f^2)$. [DirectError](Liouville/DirectError.lean) derives it from an absolute-mean error for a smoothed test and a mean-square approximation. [SoftCut](Liouville/SoftCut.lean) uses a linear ramp of relative width $\varepsilon^2/16$ and proves mean-square error at most $(\varepsilon/2)^2$. [OneCut](Liouville/OneCut.lean) proves that the restricted segment meets at most two source tiles when $T\le pH$ for source width $H$.

[SmoothBridge](Liouville/SmoothBridge.lean) requires a suitable fixed orbit class for each generated source, with this tile-width condition, the direct theorem for the ramped tests (SmoothClass), and the catalog inverse theorem. The assignment route above supplies this alignment from Compatible. The function Compare requires the subgrid comparison data for the absolute difference of two explicit normalized integer cube averages. The prime counts and energy estimates do not establish that comparison. SampleReturns is still needed as well.

## Integer cubes on intervals

The interval endpoint takes OddInput, PrimeAsymptotics, MertensInput and, for each $k\ge4$, DenseInput, ChartInverse and **IntervalInput** for the same eligible charts. It constructs the window models used by the cube endpoint below. The interval norm, its inequalities, the bound on vertex distributions and the tiling are checked in Lean.

For a positive length $L$ and dimension $d>0$, [IntegerCube](Liouville/IntegerCube.lean) uses all tuples $(x,h_1,\ldots,h_d)$ with $0\le x<L$, signed integer steps in $[-L,L]$, and every vertex $x+\sum_{i\in A} h_i$ in $[0,L)$. Repeated vertices and zero steps are included. Each tuple is counted once. The norm raised to $2^d$ is the average of the products of the real input function on these vertices.

[IntegerMarginal](Liouville/IntegerMarginal.lean) gives a uniform bound on any vertex distribution relative to the uniform distribution on the interval. Keeping the starting point and all steps between zero and $\lfloor(L-1)/(d+1)\rfloor$ gives at least $(L/(d+1))^{d+1}$ valid cubes. A chosen vertex and the step vector determine the starting point, so there are at most $(2L+1)^d$ tuples over a given site. The resulting density bound is $3^d(d+1)^{d+1}$.

[FaceSplit](Liouville/FaceSplit.lean) and [FaceCS](Liouville/FaceCS.lean) reindex the sum by all steps except one and the two starting points of the parallel faces. Zero extension kills invalid tuples. The two face sums factor for each choice of the other steps. Cauchy–Schwarz then bounds the squared mixed sum by the product of the sums obtained by reflecting either face. A diagonal sum is a sum of squares. [BoxInequality](Liouville/BoxInequality.lean) iterates the reflection inequality over the coordinates and proves the Gowers–Cauchy–Schwarz inequality. [IntervalTriangle](Liouville/IntervalTriangle.lean) expands the sum at every vertex to prove the triangle inequality and normalizes by the norm of the constant one function. [IntegerModel](Liouville/IntegerModel.lean) identifies the normalized power with the finite cube list in the window model.

[FullTiles](Liouville/FullTiles.lean) uses every full aligned interval $[jT,jT+T)$ in $(X,X^2]$. Tests on the full intervals are joined into a single array, assigning zero elsewhere. [IntervalTests](Liouville/IntervalTests.lean) and [IntervalWindows](Liouville/IntervalWindows.lean) use an indexed family of orbit classes containing zero and closed under negation and boundedly many clipped linear updates, with a change of complexity allowed. Lean proves closure of the fitting procedure and converts absolute correlation on one interval to a nonnegative oriented witness in the weighted model.

**Remaining assumptions.** The catalog still needs an instance with polynomial covers, progression stability and a bounded inverse theorem on single intervals. The latter is stated as Catalog.Inverse. The statement allows the threshold and test complexity to depend on the amplitude and requested cube power. The schedule must supply lengths satisfying the growth, width and stride requirements. Interval.Restrictions still requires the restricted-grid comparison, energy, response and direct estimates in Fit.Grid for the actual residuals. SampleReturns remains separate. Neither the general grid estimates nor the return data are justified simply by quoting an inverse theorem.

## From bounded inverse theorems to unbounded residuals

The cube endpoint takes OddInput, PrimeAsymptotics, MertensInput and, for each $k\ge4$, DenseInput, ChartInverse and **CubeInput** for the same eligible charts. CubeInput still requires a concrete collection of local tests, finite cube models, subgrid estimates and SampleReturns. The bound on the average base cube power has been derived in Lean from simpler conditions. The earlier power endpoint remains available.

### Choosing parameters without a circular threshold

Suppose $M\ge2$, $q>M$, and $\mathbb E |f|^q\le A$ for the normalized harmonic mean on a window. We want a bounded approximation with small correlations. Clipping alone can lose more correlation than the inverse theorem guarantees, since that guarantee can depend on the clipping height.

[GreedyFit](Liouville/GreedyFit.lean) fits $a=\operatorname{clip}(f/R)$, with clipping to $[-1,1]$. Start with $h=0$. Whenever some test $g$ has $|\mathbb E(a-h)g|\ge\eta$, replace $h$ by $\operatorname{clip}(h\pm\eta g)$ with the appropriate sign. The squared loss drops by at least $\eta^2$. For any integer $N>1/\eta^2$, Lean proves the existence of a fit reachable within $N$ steps with all correlations below $\eta$ and loss no larger than the starting loss.

[FitError](Liouville/FitError.lean) proves that $b=R(a-h)$ satisfies $|b|\le2R$ and
$$
\mathbb E|f-b|^M \le R^M\left((3^M+2)R^{-q}\mathbb E|f|^q+2R^{-1}|\mathbb E fh|\right).
$$
The loss difference has nonpositive mean. On $|f|\le R$ the normalized error is exactly $h$, so its $M$th power is bounded by $h^2$. The complementary region is paid for by the higher moment.

[FitTransfer](Liouville/FitTransfer.lean) chooses $R$ and a correlation tolerance $\delta$ using only the desired error and moment data. The bounded inverse theorem can then specify an arbitrarily small positive threshold. This determines $\eta$ and $N$, and hence the complexity of the tests needed against the original residual. The required hypothesis is small correlation with every reachable fit. In the endpoint this follows from the menu closure condition and the previously proved uniform projection bound.

### Weighted tiles and the remaining hypotheses

[TileGauge](Liouville/TileGauge.lean) sums local inverse witnesses with nonnegative orientation. [TileTransfer](Liouville/TileTransfer.lean) proves **Scheme.unbounded**. Given the stated local inverse, patching, closure and norm bounds, for every target error there is a single test complexity and positive correlation threshold forcing the weighted average of the $M$th powers below that error on sufficiently late windows. [TileGrid](Liouville/TileGrid.lean) and [GridBridge](Liouville/GridBridge.lean) apply this with $q=2M$ and complete LiftSample from the remaining grid data.

[WindowLayout](Liouville/WindowLayout.lean) and [WindowPatch](Liouville/WindowPatch.lean) use disjoint blocks in the harmonic window. The site at index $i$ represents the integer $i+1$. Each block is weighted by its cardinality times the reciprocal of its endpoint plus one, divided by the window mass. For a test assembled from local tests and zero on the omitted sites, the error in the one-sided correlation comparison is at most $e$ whenever the block width times the signal bound is at most $(x+1)e$.

[CubeMarginal](Liouville/CubeMarginal.lean) uses a finite list of $M$-vertex configurations on each tile. If every vertex distribution is dominated by $d$ times the uniform tile measure, the weighted average cube power is at most $Md\,\mathbb E|f|^M$. [CubeScheme](Liouville/CubeScheme.lean) assembles these deductions. A concrete WindowsModel must still provide the actual cubes and their norm identity, triangle inequality, vertex distribution bound, sufficiently narrow tiles, bounded local inverse theorem, and test families closed under gluing and finite clipped updates. [CubeBridge](Liouville/CubeBridge.lean) also requires the restricted cube comparisons, energy estimate, direct inequality and response identity in Grid. The required energy bound must be independent of the approximation tolerance. These hypotheses and the separate return argument are substantial outstanding work.

## What the power endpoint assumes

**PowerInput** replaces MenuInput below. It still requires the concrete families of tests and the return data. For each pair of disjoint groups, the finite sample argument may now choose a positive even moment order $q=2p+2$ before the rational approximant is selected. It may assume both
$$
 \mathbb E |u|^q \le C_q,\qquad
 \mathbb E |w|^q \le 1+2^q C_q
$$
on the windows where it constructs LiftSample. Here $u$ is the group lift, $w$ approximates its projection and the expectation uses normalized harmonic weights. The bound $C_q$ is independent of the window, the number of groups and the approximation tolerance. The choice of $w$ can depend on $q$. Lean does not claim one approximant works for every order simultaneously.

[DivisorMean](Liouville/DivisorMean.lean) proves that the harmonic probability of divisibility by $d>0$ on $(x,x^2]$ is at most $5/d$ for $x\ge2$. [GroupExponential](Liouville/GroupExponential.lean) expands a product over subsets of the prime group. Pairwise coprimality turns each product of indicators into a single divisibility condition. For the unnormalized group sum $S$ this gives
$$
 \mathbb E e^{|S|} \le 5\exp\left((e-1)\sum_{p\text{ in group}}1/p\right).
$$
[GroupPowers](Liouville/GroupPowers.lean) uses MertensInput to bound the band mass eventually between $(\log 2)/2$ and $1+\log 2$. The resulting normalized moment constant is
$$
 C_q=5q!\,(2/\log 2)^q\exp((e-1)(1+\log 2)).
$$

[ClipPower](Liouville/ClipPower.lean), [PowerProbe](Liouville/PowerProbe.lean) and [MomentApprox](Liouville/MomentApprox.lean) construct an approximant with controlled moments. A coarse approximation fixes a rational clipping height $R>0$. A second approximation $v$ is taken with error below $1/(2R^{q-1})$ and below a quarter of the requested tolerance. Clipping it to $[-R,R]$ gives another scaled rational sample $w$. The unit bounded probe $(w/R)^{q-1}$ belongs to the same layer. Projection orthogonality controls its pairing with $v-u$. Lean averages the pointwise inequality
$$
 |w|^q\le 2R^{q-1}(v-u)(w/R)^{q-1}+(2|u|)^q.
$$
[PowerBridge](Liouville/PowerBridge.lean) combines these estimates with the uniform test bound on an ultrafilter-large set of windows. The outstanding implication in PowerSamples still requires concrete inverse theorem and subgrid estimates. Moment bounds alone do not supply it.

## What the menu endpoint assumes

The menu endpoint uses the same number theory and inverse theorem parameters as the chart endpoint below. It replaces LibraryInput by **MenuInput**. This requires families of bounded tests at each depth, complexity and window, with the local covering property for every sequence of choices. For the library built from these families it requires the finite LiftSample implication in TestMenus.Samples and the return data in SampleReturns. The implication is an additional hypothesis. Its usefulness depends on obtaining estimates uniform in the rational approximant, which may have a large scale factor.

## What the chart endpoint assumes

In addition to OddInput, PrimeAsymptotics and MertensInput, the endpoint takes the following for every word length $k\ge4$.

- **DenseInput** is the initial-interval uniformity statement for the von Mangoldt discrepancy.
- **ChartInverse** gives a correlated Boolean indicator for each large normalized cube average. For each positive approximation tolerance it supplies a single compact path model and Lipschitz bound for all indicators at that scale. The admissible paths must have bounded coordinate descriptions, polynomial variation on prefixes and stability under positive integer progressions. The indicator may depend on the input function. The same indicator must work at every approximation accuracy.
- **LibraryInput** asks for additional starting arrays and depths supporting the prime-group estimates and return argument, for forecasts from the same eligible chart classes. This is a substantial part of the original argument. A proof for concrete nilsequences is still needed.

[ChartInverse](Liouville/ChartInverse.lean) selects a suitable prime modulus from the dyadic prime count, compares normalized and unnormalized cube thresholds and converts the indicator mean-square approximation into the absolute-error estimates. It deduces FirstInputs with the same test property used in the forecast construction. Neither the chart inverse statement nor the library hypothesis is assumed as a project axiom. Both are explicit theorem parameters.

## Compact paths and the signed forecast

[ObservationNet](Liouville/ObservationNet.lean) constructs a finite uniform net for all bounded observations with a fixed Lipschitz constant on a compact metric target. It records quantized values on a finite set of points, then chooses a representative for each occupied code. [CoefficientMesh](Liouville/CoefficientMesh.lean) rounds each coordinate in a unit box to a mesh of step $B^{-(r+1)}$. A sensitivity bound $CB^r$ therefore incurs at most $C/B$ additional error. [OrbitCharts](Liouville/OrbitCharts.lean) combines these results into a cover of polynomial size in the prefix length for any class satisfying the stated coordinate hypotheses.

[RealTable](Liouville/RealTable.lean) extends the signed Boolean forecast table $p$ by clipping
$$
 x\longmapsto \max_{b\in\{0,1\}^d}
   \left(\operatorname{readMark}(p(b))-2\sum_i |x_i-b_i|\right)
$$
to $[-1,1]$. The extension is exact on the corners and has Lipschitz constant two in the sum metric. [TableCover](Liouville/TableCover.lean) bounds the covering number using one finite table and a net point for each input. [TestOrbits](Liouville/TestOrbits.lean) applies this construction to the partition tests on every full tile. Mean absolute error $\delta$ per test gives at most $2d\delta$ for the signed forecast. The same test hypothesis yields RealCovers.

[Realign](Liouville/Realign.lean) passes from long tiles beginning at $x+1$ to short tiles of length $U$ aligned from zero. At most the first $U$ sites of each original tile can disagree with its own approximant, adding at most $2U$ to its total error. [PredictorScale](Liouville/PredictorScale.lean) extracts a positive exponent $b$ from GoodPath so that $U=\lfloor(\log x)^b\rfloor$ is negligible relative to the selected prime scale. If $9a\le b$ then $U$ eventually accommodates a full block at every required prime stride.

[HarmonicFit](Liouville/HarmonicFit.lean) controls the harmonic mean including the incomplete end tile. [ForecastRows](Liouville/ForecastRows.lean) constructs the bounded predictor with eventual error at most $1/(2k)$, preserving the choice of a sufficiently small positive band exponent for later. [ForecastBridge](Liouville/ForecastBridge.lean) proves **disjunctive_of_forecasts** under the test approximation and library assumptions.

## Main reduction

[MissingWord](Liouville/MissingWord.lean) and [ExactTiles](Liouville/ExactTiles.lean) prove **missing_labels**. Assume odd logarithmic Chowla, two prime number theorem limits and the two uniformity inputs described below. If a nonempty sign word of length $k$ is absent beyond some index, then for any $r>0$ Lean constructs a growing sequence of windows, a tile forecast $Q$ and a ternary label $D$. At every site $D$ is blank or carries the true sign. Eventually
$$
  k\,\mathbb P(D\ne 0)>2-r,\qquad k\,\mathbb P(Q\ne D)<r.
$$
The probability is normalized harmonic mass on the window. Lean proves the iterated zero entropy rate of the underlying remote labels. Under RealCovers, Lean also proves zero entropy rate for the final labels $D$ along growing sublinear blocks.

[EntropyBridge](Liouville/EntropyBridge.lean) proves **disjunctive_of_rates** via [Bridge](Liouville/Bridge.lean). For each $k\ge4$ the two stages must use the same class of admissible tests. FirstInputs supplies the initial-interval uniformity estimate and the inverse theorem in indicator form. Lean extracts a subsequence with convergent coverage and transfers the entropy bound. LowRateCountInput requires, for some $0<r<1$, the construction of count data for sufficiently well approximated labels, with coverage equal to a subsequential limit and error at most $1/k$. The checked Hilbert-space argument gives coverage at most that error, contradicting the displayed lower bound. LowRateCountInput is a substantial unresolved mathematical construction. The auxiliary endpoint disjunctive_of_models remains available.

## One division and the array model

[DivideWindow](Liouville/DivideWindow.lean) proves the harmonic change of variables for every bounded function. For positive $p$ the difference between the mean of $p\,\mathbf1_{p\mid n}f(n/p)$ and the mean of $f$ is at most $2p$ divided by the harmonic mass when $|f|\le1$. [CountInsert](Liouville/CountInsert.lean) checks the count after inserting a band prime and bounds the error from quotients still divisible by that prime. [DivisionScale](Liouville/DivisionScale.lean) uses the dyadic lower bound on harmonic mass to prove that the cost vanishes for $8a<1$.

[DivisionSum](Liouville/DivisionSum.lean) sums over the band. [OneDivision](Liouville/OneDivision.lean) uses the Poisson recurrence to give, for each fixed $j\ge0$ and arbitrary arrays bounded by one,
$$
\mathbb E_{j+1}\left[\frac1{j+1}\sum_{p\mid n,\ p\text{ in band}} f(n/p)\right]
-\mathbb E_j[f]\longrightarrow0.
$$
Lean uses the displayed denominator on the entire window. Only the slice $N=j+1$ contributes. The operator lowerOp is the negative of this average. [DivisionOperator](Liouville/DivisionOperator.lean) proves the sign identity by complete multiplicativity and the second moment upper bound by Cauchy–Schwarz. [FirstSlice](Liouville/FirstSlice.lean) obtains equality on the slice $N=1$ and specializes all three results to the seed predictor.

[VariablePrime](Liouville/VariablePrime.lean) permits a different observation for each prime, with uniform block nets. [MixedDivision](Liouville/MixedDivision.lean) applies it to $g(m)h(pm)$, deriving the mixed identity from the joint correlation limit. StrideBlocks is the required uniform covering hypothesis for dilates. [JointNorm](Liouville/JointNorm.lean) uses the same estimate with $f(pm)$ on $N=1$. Exactly one prime contributes and the observation becomes $f(n)$. Since $\pi_1=(\log 2)\pi_0$, this proves preservation of the limiting mean under the joint average. Applying it to squares supplies the second joint norm without a tail estimate for large counts.

[ArrayModel](Liouville/ArrayModel.lean) starts with candidate continuous linear maps and scalar readings on bounded arrays whose scalar multiples are dense. It derives the isometry of $J$, contraction of $R$, isometry of the first $R$, both sign identities and the mixed identity on the entire spaces. [ArrayExtension](Liouville/ArrayExtension.lean) constructs CountModel using ordinary operator readings, closed tile spaces with dense scaled generators and the projected group hypotheses below. [ArrayGenerators](Liouville/ArrayGenerators.lean) constructs Generators from the same data plus the ordinary correlation, distance and density hypotheses.

[ArrayBridge](Liouville/ArrayBridge.lean) proves **disjunctive_of_arrays**. The seed array may be represented on a further subsequence with the same exponent. Equality of its sign functionals with the extracted limits then follows by uniqueness of limits. ArrayInput requires the existence of these candidate spaces, operators and readings, as well as the projected group, constraint and return data. The constructor verifies implications among these hypotheses. It does not build the spaces by completion or establish all scalar limits.

## Constructing the ordinary Hilbert space

[LimitSpace](Liouville/LimitSpace.lean) starts with a real vector space $V$, a linear array map $v$, and convergence of the harmonic averages
$$
 q(x,y)=\lim_n \operatorname{meanOn}_{X_n}\big(v(x)_n v(y)_n\big).
$$
Lean proves that $q$ is symmetric, bilinear and positive semidefinite. The separated completion gives a complete real inner product space $H$ and a dense linear map $i:V\to H$ satisfying $\langle i(x),i(y)\rangle=q(x,y)$. Arrays of limiting norm zero map to zero.

[LimitOperator](Liouville/LimitOperator.lean) shows that any linear map into a complete normed space bounded by $C\|i(x)\|$ descends to the image and extends uniquely to $H$. [LimitSign](Liouville/LimitSign.lean) proves the finite mean-square inequality for Liouville sign correlations and constructs the ordinary correlation functional from its scalar limits. [LimitRepresentatives](Liouville/LimitRepresentatives.lean) selects bounded representatives while preserving a designated seed exactly, proves density of their scalar multiples and verifies the distance formula.

[LimitSlices](Liouville/LimitSlices.lean) specifies SliceData. It requires a common auxiliary space $E$ with linear maps on $V$ for the ordinary and divided arrays on each count slice. Their scalar readings and the covering assumptions imply the required norm bounds. [BuildModel](Liouville/BuildModel.lean) extends those maps to $J_j,R_j$ on $H$, defines $L_j$ by pairing $R_j$ with the slice sign vector and constructs $U$ by projection onto the image of $J_0$. In particular,
$$
 \langle Ux,y\rangle=\langle R_0x,J_0y\rangle.
$$
The mixed limit identifies the joint average with the negative of this inner product. The constructor also supplies OrdinaryData for any constraint set contained in the closure of the bounded generators.

[SliceBridge](Liouville/SliceBridge.lean) proves that GramInput implies ArrayInput. GramInput still asks for the array family on a common subsequence, its limits, the auxiliary space and its slice readings, the extension for ordinary prime counts, the invariant constraint and the return data. The completion theorem handles the ordinary space once those array limits exist.

## Auxiliary space and count slices

[UltraArrays](Liouville/UltraArrays.lean) constructs the auxiliary Hilbert space from all arrays with eventually bounded harmonic mean square. Cauchy bounds put each pair average in a compact interval eventually. One ultrafilter refining the tail filter defines a positive semidefinite bilinear form on all these arrays. Lean proves agreement with every existing ordinary limit. This construction needs no simultaneous convergence of arbitrary pairs of auxiliary arrays.

[SliceMask](Liouville/SliceMask.lean) embeds a count slice by multiplying each array by the event indicator and dividing by the square root of the event frequency. The ordinary product mean of two masked arrays equals their conditional product mean, including at zero frequency under Lean's division convention. Positive limiting Poisson probabilities give the unit norm of the masked sign vectors.

[ScalarData](Liouville/ScalarData.lean) constructs the linear slice maps and their readings. [ScalarOperators](Liouville/ScalarOperators.lean) reselects each bounded generator as the distinguished seed to apply the raw second moment formula to that exact representative. The resulting norm bound for the raw operator is $\sqrt{1+1/\log 2}$. Lean extends both ordinary operators and checks all three readings required by ArrayModel.Extension.

[MaskedClip](Liouville/MaskedClip.lean) proves the divided array is bounded by one on the relevant slice. The pointwise nearest-point inequality for clipping to $[-1,1]$ passes to the auxiliary norm. [ScalarConstraint](Liouville/ScalarConstraint.lean) extends the distance inequality by density to the closed constraint set, assuming convex bounded generators closed under pointwise clipping. [ConstraintCut](Liouville/ConstraintCut.lean) uses the nearest point in that set to define a compatible cutoff on each isometric image, leaving other auxiliary vectors fixed. [ScalarBridge](Liouville/ScalarBridge.lean) assembles the resulting model.

## A single subsequence for all readings

[SampleBounds](Liouville/SampleBounds.lean) and [SampleStats](Liouville/SampleStats.lean) verify that a uniform change of at most $\delta$ in each bounded input changes any required scalar statistic by at most $2\delta$. The statistics are ordinary sign correlations, conditional sign correlations, ordinary pair means, joint prime averages and conditional squares of divided arrays. The last statistic can be evaluated with the divided array set to zero away from its slice.

[SampleExtract](Liouville/SampleExtract.lean) assumes a sequence of bounded generators such that for every bounded generator and every positive tolerance, one sequence member approximates it at **all sites on all sufficiently late windows**. Compactness on a countable product supplies a single subsequence for every pair of sequence members and every statistic. The error estimate and the Cauchy criterion transfer convergence to all bounded generators. [SampleData](Liouville/SampleData.lean) passes to scalar multiples and preserves the covering hypotheses. [SampleBridge](Liouville/SampleBridge.lean) retains the seed along the extracted subsequence and proves **disjunctive_of_samples**.

## Generating bounded arrays and closed tile spaces

[ArrayFormula](Liouville/ArrayFormula.lean) constructs the subspace of arrays given by finite formulas in countably many starting arrays. The formulas allow addition, products, real scalar multiplication and pointwise clipping to $[-1,1]$. Lean proves uniform boundedness for each formula, convexity of the unit ball and the rescaling property.

[FormulaApprox](Liouville/FormulaApprox.lean) proves that formulas with rational coefficients approximate arbitrary formulas uniformly over all windows and sites. For a product, if the two original factors have bounds $A,B$ and their errors are at most $\delta\le1$, the product error is at most $\delta(A+B+1)$. Clipping the rational approximants preserves accuracy for unit-bounded targets. This supplies the countable approximation hypothesis of Sample.Family.

[FormulaNets](Liouville/FormulaNets.lean) propagates ordinary and prime-stride covers through the formulas. Intermediate nets may have entries outside the unit interval. Clipping their entries at the end gives valid bounded nets. [GeneratedFamily](Liouville/GeneratedFamily.lean) puts the predictor first in the list of starting arrays and builds the family used in the simultaneous extraction.

[GeneratedTiles](Liouville/GeneratedTiles.lean) and [LayerChoice](Liouville/LayerChoice.lean) assign a natural depth to each starting array. Layer $i$ uses formulas in arrays of depth at least $i$, with the others replaced by zero. Its image has a closed linear span in the completed space. Lean proves nesting of the underlying layers, density by rescaled bounded generators, and approximation of bounded points by bounded generators in the same layer. The last step uses contraction of clipping against any point in the closed constraint set. [GeneratedBridge](Liouville/GeneratedBridge.lean) proves the resulting conditional endpoint **disjunctive_of_generated**.

## Covering progressions across tile boundaries

[ProgressionNet](Liouville/ProgressionNet.lean) treats a length $B$ progression of step $d$ on tiles of length $T\ge dB$. It uses the last index still in the first tile and the exact offset of the next sample in the second tile. A list of $N$ single-tile approximants therefore gives at most $BN^2$ approximants for all starting positions, including progressions entirely inside one tile.

[OrbitCover](Liouville/OrbitCover.lean) assumes a bounded sequence class closed under translation and positive integer dilation with log covering number at most $C_\varepsilon\log B$. For arrays made of such sequences on sufficiently long tiles, Lean derives the two covering estimates simultaneously. [OrbitBridge](Liouville/OrbitBridge.lean) applies this to both the predictor and the additional starting arrays. Each array can use its own fixed class.

## Choosing the test library before extraction

[FixedBand](Liouville/FixedBand.lean) chooses one balanced partition of each prime band for each positive group count. [FixedGroups](Liouville/FixedGroups.lean) applies each group directly to the given generator array, proves membership in the bounded mean square space and checks that the sum represents the raw lift. This avoids changing representatives in the nonlinear estimates.

[RationalLayers](Liouville/RationalLayers.lean) proves that clipped rational formulas in the retained atoms are dense in the bounded part of each layer. Their scalar multiples are dense in the whole layer. [CountableTests](Liouville/CountableTests.lean) uses these samples as generators, so the projected group tests are indexed by natural numbers and finite group indices. The return assumption still quantifies over sequences of samples.

[Pool](Liouville/Pool.lean) and [ClosedLibrary](Liouville/ClosedLibrary.lean) start with the predictor and repeatedly add the outputs of countably many rules. Any finite prefix of the final enumeration occurs within a common stage, so the library contains all outputs even for queries reading the final enumeration itself. [ResidualRule](Liouville/ResidualRule.lean) checks finite dependence for the difference of a group lift and a rational multiple of a next-layer sample. [WindowWitness](Liouville/WindowWitness.lean) selects a test within $1/(n+1)$ of the supremum absolute harmonic correlation on window $n$ for each such query and complexity. Its array is placed at the next depth. The family of available tests on a single window may be uncountable.

[ProjectionScore](Liouville/ProjectionScore.lean) bounds the limiting absolute correlation with that witness by the Hilbert space distance to the projection. [UniformScore](Liouville/UniformScore.lean) proves **Captures.uniform**. For each group lift and each $\delta>0$ there is one rationally scaled next-layer sample within $\delta$ of the projection such that for every fixed complexity, on an ultrafilter-large set of extracted windows, **every** test of that complexity has absolute correlation below $\delta$ with the residual. The set of windows may depend on the complexity. This is an ultrafilter statement and gives no rate of convergence.

[MenuBridge](Liouville/MenuBridge.lean) applies this theorem with the smaller of the requested projection tolerance and the threshold in Samples. Intersecting the two sets of windows yields the finite samples needed by RowTest. The implication from small test correlations to these finite samples and the separate return data remain open for concrete nilsequences.

## The common second moment

[DoubleWindow](Liouville/DoubleWindow.lean) proves the substitution $n=pqt$ for distinct band primes. Dividing both window endpoints by $p$ and then by $q$ gives an endpoint cost bounded by $2(p+q)$ before normalization. The count increases by two unless one of the two primes divides $t$. [OffDiagonal](Liouville/OffDiagonal.lean) and [OffLimit](Liouville/OffLimit.lean) sum over ordered distinct pairs. Uniform stride covers and count independence apply to the products $g(pt)g(qt)$.

The argument uses the same finite off-diagonal sum on every slice. It never needs to add the missing diagonal back into that sum. Write $Z=\log 2$, and let $R_j$ act on count $j+1$. [ExpandCount](Liouville/ExpandCount.lean) separates the diagonal. [CommonMoment](Liouville/CommonMoment.lean) shows that for each fixed $j\ge0$ the limit of the common weighted sum equals
$$
 Z^2\frac{(j+2)\|R_{j+1}x\|^2-\|x\|^2}{j+1}.
$$
Taking $j=0$ identifies the quadratic term as $B(x)=2\|R_1x\|^2-\|x\|^2$. Uniqueness of limits, the first-slice identity and continuity on the dense family then give $(j+1)\|R_jx\|^2=\|x\|^2+jB(x)$ for all $x$ and all $j\ge0$.

[OrdinaryPair](Liouville/OrdinaryPair.lean), [OrdinaryLift](Liouville/OrdinaryLift.lean) and [LiftMoment](Liouville/LiftMoment.lean) compare the unconditioned off-diagonal with the same sum and compute the ordinary diagonal separately. The count model constructor now derives $\|Sx\|^2=\|x\|^2/Z+B(x)$ and $\langle Sx,y\rangle=\langle Ux,y\rangle$ from the candidate operators' scalar readings. The previous assumption of the second-moment formula for higher counts has been removed.

[BalanceGroups](Liouville/BalanceGroups.lean) partitions the primes by repeatedly placing the next weight in a lightest group. The discrepancy from the average is at most the largest individual weight. [GroupBound](Liouville/GroupBound.lean) and [GroupLimit](Liouville/GroupLimit.lean) prove $K\|S_i x\|^2\le\|x\|^2/Z+1/K$ for unit-bounded generators in groups of limiting mass $Z/K$. [GroupReading](Liouville/GroupReading.lean) supplies PrimeGroups for such a generator given the group-vector readings and orthogonality. 
### Projecting the prime groups

[HilbertCut](Liouville/HilbertCut.lean) constructs the closest point in the isometric image of a closed subspace of a complete real inner product space. Only the source needs to be complete. Lean proves orthogonality, uniqueness, compatibility with finite sums and scalars, and the contraction bound.

[ProjectedGroups](Liouville/ProjectedGroups.lean) asks for subsequential group vectors with the prescribed sum and scalar second moments on bounded generators. For distinct groups it also needs LiftTest for the residual against the other group. Lean projects the vectors, derives the two orthogonality relations, applies the group estimate and extends the resulting residual inequality to the whole tile space by continuity. Extension.split is now a theorem. CountModel needs only the squared residual bound.

[LiftSample](Liouville/LiftSample.lean) and [LiftOrthogonal](Liouville/LiftOrthogonal.lean) formalize how finite estimates imply the required orthogonality. With tile and prime weights each of total mass at most one, small mean base cube powers and the subgrid comparison imply a restricted norm average at most $3\tau$. For a projection approximant $w$ at distance at most $\tau$ from $y$, the sample hypotheses give
$$
 |\langle u-y,v\rangle| \le \varepsilon(1+B)+(1+3C+\|v\|)\tau .
$$
The energy bound $B$ is fixed. The direct estimate constant $C$ may depend on $\varepsilon$ and must work for arbitrarily small $\tau$.

[TileCut](Liouville/TileCut.lean), [CutDirect](Liouville/CutDirect.lean) and [ScaledCut](Liouville/ScaledCut.lean) supply a finite step toward constructing those samples. For $N\varepsilon^2\ge8$, a single sharp switch between two bounded tests can be smoothed with a cutoff of Lipschitz constant at most $8/\varepsilon^2$ on the rescaled interval. The squared difference sums to at most $N\varepsilon^2$. A uniform direct estimate for the smooth blends therefore implies the LiftSample direct bound with energy equal to the mean square of the residual.

[UltraGroups](Liouville/UltraGroups.lean) constructs the group vectors in the auxiliary space, proves their sum equals the raw lift and obtains a common sequence of windows realizing their limiting energies. [RowTest](Liouville/RowTest.lean) reduces LiftTest to finite-window LiftSample estimates occurring frequently along the chosen ultrafilter. Passing to the limiting correlation costs half the error allowance.

The finite samples remain hypotheses. One must construct the approximants, prove small base cube norms using the inverse theorem, realize the subgrid comparison for the actual cubes, apply the analytic direct estimate and link the sampled responses to the finite-window correlation.


## Count independence and extraction

[CountFrequency](Liouville/CountFrequency.lean) instantiates the general Poisson law with the full logarithmic bands. It uses the Chinese remainder estimate harmonic_count. With $P$ the product of the primes in the band, the absolute difference between the harmonic frequency and independent probability is at most $2P/(x+1)$ for $x\ge 2$. Both converge to $\pi_j=e^{-\log 2}(\log 2)^j/j!>0$. [Condition](Liouville/Condition.lean) proves that convergence of the normalized sign correlation using either probability is equivalent to convergence of the unnormalized slice moment to $\pi_j$ times the proposed limit.

[NetWindow](Liouville/NetWindow.lean) and [Independence](Liouville/Independence.lean) prove the count lemma for bounded observations with subexponential uniform block nets. Using a uniform prior over the net and the two tilt parameters $u$ and $-u$ gives absolute covariance at most $12u$ for a net at accuracy $u^2$ with log cost per site at most $u^2/2$, once the window is large enough. The cutoff is uniform over those observations. For each fixed $j$, ShortBlocks.difference proves
$$
\mathbb E[g_n\mid N=j]-\mathbb E[g_n]\longrightarrow 0.
$$
The ordinary means need not converge. [SlicePair](Liouville/SlicePair.lean) proves closure under products and transfers limiting inner products to every fixed count slice. This version uses a small uniform net for the observation. The seed proof separately handles the nonuniform distribution of the low-entropy labels.

[SliceExtraction](Liouville/SliceExtraction.lean) extracts ordinary and conditional limits simultaneously for a countable collection of bounded observations. For sign correlations it constructs the representative used in the mixture argument. [SeedLimits](Liouville/SeedLimits.lean) applies this to a tile predictor, proves equality of the ordinary and slice second moments in the limit, and transfers common lower bounds from the slices to the ordinary correlation.

[GeneratorBridge](Liouville/GeneratorBridge.lean) proves **disjunctive_of_generators**. GeneratorInput asks for a TilePredictor and a realization for every choice of its SeedLimits. Lean proves existence of those limits and constructs the required SliceModel. The remaining Realized structure includes the count model, its generator data and return estimates, and equality of the seed's linear functionals with the extracted correlations. These data must still be constructed. This endpoint separates the scalar extraction from the model construction and imposes a requirement on every admissible choice of scalar limits. The older endpoint disjunctive_of_slices also allows a construction tailored to a single choice.

## Full logarithmic bands and the seed

[SliceModel](Liouville/SliceModel.lean) proves **disjunctive_of_slices**. The theorem takes odd logarithmic Chowla, the two prime asymptotics, MertensInput, and, at each length, a common test class with RealCovers, FirstInputs and SliceInput. The last hypothesis still contains the limiting count model, a bounded structured predictor, the geometric and arithmetic hypotheses for its return argument and identification of its slice correlations. SliceInput.count derives LowRateCountInput with $r=1/4$. The prediction error is $1/k$. The theorem constructs the finite seed windows internally.

[LogBand](Liouville/LogBand.lean) takes Mertens' second theorem as an explicit parameter. It deduces the reciprocal mass limit $\log 2$ for **all** primes $R^4<p\le R^8$ and proves both finite mass bounds eventually. [BandPeriod](Liouville/BandPeriod.lean) sets $R=(\log x)^a$ for $0<a<1/8$. The primorial bound gives $\prod p\le 4^{\lfloor R^8\rfloor}\le\sqrt{x}$ eventually. Here the Lean harmonic window is $(x,x^2]$. The scale uses the logarithm of the lower endpoint. The manuscript uses the logarithm of the upper endpoint. This changes the radii by a fixed factor. The subsequent arithmetic estimates must use the same convention as the Lean model.

[Splice](Liouville/Splice.lean) covers every block of length $B=\lfloor R\rfloor$ by two single-tile approximants and a cut position. A common list of size $N$ for segments inside tiles of length at least $B$ yields a list of size $BN^2$ for the full blocks. The extra cost per symbol tends to zero. The single-tile covering property TileNet remains an input for each accuracy.

[LogSeed](Liouville/LogSeed.lean) defines sliceValue as the harmonic average of the sign times the predictor times the indicator of exactly $j$ prime divisors from the band, divided by the independent residue probability rowMean. This denominator is positive eventually. The comparison with empirical conditioning is proved in Condition.lean. Under the entropy, coverage, approximation and net hypotheses, LowRate.slice_floor proves that for every fixed $j$ and every $c<m-1/k$, eventually sliceValue exceeds $c$. No convergence of the correlations is required for this estimate. SliceModel.windows uses convergence to the specified linear functional to supply the seed data for PredictionData.

## Entropy of the final labels

[RoundNet](Liouville/RoundNet.lean) defines RealCovers. At every positive mean error, each admissible Boolean test (including the padding test) on a sufficiently long tile must admit a real approximant. Its interior blocks of length $B$ must have a common sup norm net of radius $1/4$ and size $\exp(o(B))$. The quantifiers allow the tile cutoff to depend on $B$. Rounding a net entry at $1/2$ makes a mistake only if the original approximation error is at least $1/4$. Different overlapping blocks may choose different net entries. A single nonnegative function on the tile bounds their pointwise errors.

[TruthTable](Liouville/TruthTable.lean), [BookError](Liouville/BookError.lean) and [ForecastCode](Liouville/ForecastCode.lean) carry this estimate through a partition using at most $d$ Boolean tests. For a list of $N$ binary blocks, the decoder records $d$ indices and a ternary truth table at total log cost $d\log N+2^d\log 3$. A wrong output requires at least one wrong input. If the error envelopes each average at most $e$ on a tile of length $T$, the sum of the minimal Hamming losses over its starts is at most $dBTe+B^2$. The last term pays for boundary starts. The harmonic averaging argument includes the incomplete tiles.

[LabelRate](Liouville/LabelRate.lean) combines this code with the zero entropy remote tape using the agreement estimate. [LongRate](Liouville/LongRate.lean) upgrades the iterated rate to a uniform bound. For each $\varepsilon>0$ there exist $a>0$ and $\rho>0$ such that eventually, simultaneously for $a\le B\le\rho(X_n+1)$,
$$
  (H(D_n[0,B))+\log 2)/B\le\varepsilon/2.
$$
Here the block origin is sampled with harmonic weights. The proof bounds a prefix by the next multiple of $a$ and estimates the shifted chunk entropies. In particular this applies along every growing $B_n=o(X_n)$.

[SeedLabels](Liouville/SeedLabels.lean) and [SeedForecast](Liouville/SeedForecast.lean) turn this rate into the compression field of SeedWindow. For $k>0$, an eventual disagreement probability at most $1/(4k)$ between $Q$ and $D$, and a bounded predictor within mean absolute error $1/(2k)$ of the signed forecast, give seed error $1/k$. This uses the factor two for opposite signs. LowRate.seed_forecast still needs a coverage limit, growing sublinear blocks and arbitrarily late SeedTests at each accuracy. SeedTests specifies the prime band, period bound, predictor net and representative correlation. This lemma is available for constructing PredictionData. The chart endpoint supplies the forecast and covering estimates under its stated hypotheses.

[PrimeBand](Liouville/PrimeBand.lean) constructs finite sets of primes at least $B^3$ with reciprocal sum between $1/2$ and $3/4$ by trimming a set given by Mathlib’s finite prime reciprocal estimate. [BandSchedule](Liouville/BandSchedule.lean) fixes these sets as bandAt before the tests are chosen. For any countable family of tests with iterated limits, scheduled_bands selects a common growing sublinear block length and preserves those limits. For every fixed count the band size conditions eventually hold, and the prime product divided by the starting scale plus one is negligible relative to harmonic mass. The proof does not give the iterated limits themselves. In particular a choice of bands with extra geometric restrictions needs separate justification.

## Build and audit

Lean and Mathlib are pinned to v4.24.0. Install elan, then from the project directory run

~~~sh
lake exe cache get Mathlib.NumberTheory.LSeries.DirichletContinuation Mathlib.NumberTheory.DirichletCharacter.Orthogonality Mathlib.NumberTheory.DirichletCharacter.Bounds Mathlib.RingTheory.RootsOfUnity.Complex Mathlib.Analysis.Fourier.AddCircle Mathlib.Analysis.InnerProductSpace.Continuous Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.NumberTheory.SumPrimeReciprocals Mathlib.NumberTheory.VonMangoldt Mathlib.Data.Nat.Totient Mathlib.Data.ZMod.Basic Mathlib.NumberTheory.Primorial Mathlib.Analysis.Real.OfDigits Mathlib.Data.Nat.Factors Mathlib.Analysis.InnerProductSpace.Projection.Minimal Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FinCases Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Topology.Baire.CompleteMetrizable Mathlib.Topology.Baire.Lemmas
bash verify.sh
~~~

See [verification.txt](verification.txt) for the latest combined build and audit. [AuditFast.lean](AuditFast.lean) uses Lean’s axiom collector with one shared visited set for the entire core import. The longer Audit.lean prints individual axiom lists, recorded incrementally in audit.txt. If the Azure cache is unavailable, use the environment variable USE_FRO_CACHE=1 for the cache command. The source archive excludes downloaded dependencies and compiler outputs. See [audit.txt](audit.txt) for a recorded build, printed axiom sets, theorem statements and the full types of the remaining inputs.

## What Lean has proved

- [Digits](Liouville/Digits.lean) uses the length of the prime factor list, including repetitions. The constant equals the series with summand $(1-\lambda(i+1))/2^{i+2}$ at zero-based index $i$. There is a zero after every cutoff, which rules out an infinite tail of ones. The proof recovers the actual floor-based Mathlib digits and establishes the equivalence with recurrence of sign words.
- [Pairs](Liouville/Pairs.lean) proves all four binary pairs occur arbitrarily late, unconditionally. Consecutive integers $a,a+1$ give another consecutive pair $a(4a+3)^2,(a+1)(4a+1)^2$ with the same signs.
- [Moments](Liouville/Moments.lean) proves the finite expansion of every word frequency on $(X,X^2]$. Under the two named literature inputs below, every word of length at most three has limiting harmonic frequency $2^{-k}$. In particular all eight triples occur arbitrarily late.
- [Bands](Liouville/Bands.lean) proves the band selection argument by telescoping over blocks of indices $[n,2n)$. Each block of failed tests costs at least $\varepsilon^2/8$ of the normalized entropy budget. The prime application below proves the squared discrepancy estimate and bounds the available budget.
- [Words](Liouville/Words.lean) proves the two-certain-sites bound for a product test and its complement, including the weighted finite-law version.
- [Residues](Liouville/Residues.lean) gives an explicit reversible coupling. Process the offsets one at a time. Exchange the common residue and the site's independent residue if either equals that site's offset. The current site now agrees. For each earlier site only two ordered pairs of residues can cause new disagreement, costing $2/p^2$ in probability. This gives a whole-block bound of $B(B-1)/p^2$.
- [Product](Liouville/Product.lean) combines the permutations across a finite band of pairwise coprime moduli $p\ge B$. The Chinese remainder bijection gives a uniform integer in one complete period. The probability that any divisibility test differs from its independent counterpart is at most $B(B-1)\sum_p p^{-2}$. The centered row identity used in the information argument is also verified. The comparison counts are sums of independent Bernoulli variables, so the coupling itself needs no Poisson approximation.
- [Harmonic](Liouville/Harmonic.lean) bounds the unnormalized harmonic discrepancy of any periodic event of period $P$ on $(X,Y]$ by $P/(X+1)$, using summation by parts.
- [Transfer](Liouville/Transfer.lean) combines the preceding results for every $[0,1]$-valued test of the whole divisibility pattern. The normalized error is at most $B(B-1)\sum_p p^{-2}+P/((X+1)M)$ where $M$ is the harmonic mass of the window and $P$ is the product of the moduli.
- [Coded](Liouville/Coded.lean) applies the transfer to the prior-weighted product clipped after dividing by $B$. Its independent mean is at most $1/B$. This allows an arbitrary code at each integer. Only the clipped product needs to be periodic. The labels can remain attached to the original integers.
- [CountTest](Liouville/CountTest.lean) proves boundedness and exact centering for the indicator of exactly $j$ divisors from the band, and invariance of the row mean under changing offsets.
- [Window](Liouville/Window.lean) proves zero limiting covariance if the coded windows exist at every accuracy. If normalized cost, inverse block length, collision loss, harmonic error and approximation error are each at most $\varepsilon$, then $t$ times the covariance is at most $2t^2+5\varepsilon$ for $|t|\le 1/2$. The seed proof uses the quantitative estimate at a negative value of $t$.
- [Shift](Liouville/Shift.lean) bounds the cost of shifting a bounded test by $r$ by $2r/(X+1)$ in the unnormalized harmonic sum. The block score is compared to the one-site test using this estimate and the coding error.
- [Entropy](Liouville/Entropy.lean) defines the empirical harmonic word distribution and its Shannon entropy $H$. Mixing that distribution with the uniform prior in equal proportions gives strictly positive probabilities at an extra expected cost of at most $\log 2$ nats per block.
- [Corrections](Liouville/Corrections.lean) proves an entropy upper bound using any positive prior. Given a predicted ternary block, assign probability $1/(1+2t)$ to each predicted symbol and $t/(1+2t)$ to each alternative at that site. Mixing over predictions bounds the extra cost by $2Bt+E\log(1/t)$ nats, where $E$ is the expected number of errors and $0<t\le 1$. The encoder can depend on the sampled integer.
- [Chunks](Liouville/Chunks.lean) bounds the entropy of a remote label block of length $B=ma$ using a product of smoothed length-$a$ block laws. The bound is $m(H_a+\log 2)$ plus at most $2mB(\log 2+a\log 3)/((X+1)M)$ where $M$ is the harmonic mass. This includes the cost of shifting to each successive chunk.
- [Agreement](Liouville/Agreement.lean) applies the correction bound to the retained labels. The code stores a remote block and one of $N$ approximations to the tile block. Keeping a label only when both inputs agree never increases the number of errors from the tile approximation. Thus the entropy of the retained block is bounded by the remote block entropy plus $\log 2+\log N+2Bt+E\log(1/t)$. AgreementCode.rate combines this with the short-block bound and the explicit budget. AgreementCode.toCompression provides an alternative finite construction.
- [Compression](Liouville/Compression.lean) combines an exact code for the ternary labels with an approximate code for the bounded predictor. If the approximation list has size $N$, the cost per site is bounded by $(H+\log 2+\log N)/B$.
- [Occupancy](Liouville/Occupancy.lean) derives a recurrence by forcing one coordinate to zero. Writing $Z=\sum 1/p$, $\delta\ge\max 1/p$ and $P_j$ for the probability of $j$ hits gives $(Z-j\delta)P_j\le(j+1)P_{j+1}$ and $(1-\delta)(j+1)P_{j+1}\le ZP_j$.
- [BandSize](Liouville/BandSize.lean) obtains $P_j\ge 4^{-(j+1)}/j!$ when $1/2\le Z\le 3/4$, $B\ge\max(2,4j)$ and every modulus is at least $B^3$. The same assumptions control the earlier collision and translation losses.
- [Poisson](Liouville/Poisson.lean) derives the zero-count probability by a product estimate. The recurrence then proves $P_j\to e^{-z}z^j/j!$ for every fixed $j$ if $Z\to z$ and $\delta\to0$.
- [CountLaw](Liouville/CountLaw.lean) transfers that limit to harmonic windows for pairwise coprime moduli with negligible normalized period error. [Tight](Liouville/Tight.lean) proves the probability mass above $r$ is at most $Z/(r+1)$ and uses this to show that the limiting probabilities sum to one.
- [Mixture](Liouville/Mixture.lean) proves the ordinary correlation lower bound from slice bounds, given a bounded representative with the stated limiting correlations. It sums the nonnegative function $1+\lambda v$ over finitely many slices before passing to the limit.
- [Seed](Liouville/Seed.lean) derives the seed lower bound directly from finite windows containing the actual Liouville signs. The test $|D|-|D-g|$ is at most $\lambda g$ pointwise. The combined estimates give $\ell_j(g)\ge m-d$ for each fixed count under the displayed band-size assumptions. PredictionData now uses this theorem.
- [Information](Liouville/Information.lean) proves a direct entropy bound. Write $S$ for the expected sum of products of the coded labels and centered count indicators, $B$ for the length and $H$ for the expected negative log prior of the observed code. For $0\le t\le 1/2$ the result is $t|S|\le H+2Bt^2$. For each fixed code the product of the factors $1+tV_iZ_i$ has mean one. The prior-weighted mixture dominates the term for the observed code even when that code depends on every indicator. Taking logs and using $\log x\le x-1$ gives the estimate.
- [Coupling](Liouville/Coupling.lean) bounds the total covariance error by $4\varepsilon$ from failure probability, rounding, and translation errors at most $\varepsilon$ each. Together with the entropy bound this gives zero limiting covariance when such samples exist at every accuracy with $H/B\le\varepsilon$. This alternative coupling lemma is retained separately. The intended seed test is $|D|-|D-g|$.
- [Projection](Liouville/Projection.lean) proves the residual energy estimate from orthogonality for disjoint prime groups and a bound $d/K+c/K^2$ on each group’s squared norm. The proof sends the number $K$ of groups to infinity.
- [Counts](Liouville/Counts.lean) derives the common lift, its uniqueness, the contraction, the count error and defect estimates from the displayed moment and splitting hypotheses. At count $j+1$, the exact squared error is $(\|x\|^2-\|Ux\|^2)/(j+1)$. This gives exact equality on every positive count for fixed vectors. The clipping argument uses compatibility with the embeddings and the nearest-point inequality on each slice.
- [Fixed](Liouville/Fixed.lean) proves the positive fixed-vector argument in a real Hilbert space. It uses the nearest point of the closed convex set on which the limiting lower correlation is at least the target. This avoids Cesàro convergence and the mean ergodic theorem. The constraint set D permits a pointwise bound in applications.
- [Diagonal](Liouville/Diagonal.lean) chooses a slowly growing approximation index for countably many observables, keeping the entire sequence of harmonic windows.
- [Realization](Liouville/Realization.lean) constructs a common bounded representative from bounded generators with the stated moment limits and density. The same representative realizes the ordinary and slice correlations, the vanishing dilation error and both comparison limits for every member of a prescribed countable sequence. The count averages R are now assumed linear, as is the case for the divisor averages in the draft.
- [Rigidity](Liouville/Rigidity.lean) proves the two-denominator argument by the integer gap and Bézout identity. It eliminates the higher terms of a triangular system of integer translation coefficients in descending degree.
- [Characters](Liouville/Characters.lean) supplies explicit error budgets and the repeated-character argument. For degree bound $D$, at most $K$ upper entries in a row, translation bound $C$ and coefficient bound $L$, put $R=1+KC$. When $N>2LR^D Y^2$, the recovered coefficient of degree $d$ is within $LR^{D-d}/N^d$ of an integer. This requires the displayed Bounds on the transformed rows for two primes with the same character.
- [Translation](Liouville/Translation.lean) proves the multivariable binomial expansion of $P(qz+b)$ on the full rectangular exponent set. For $k$ variables and coordinate degrees at most $d$, it constructs the integer rows for nonconstant coefficients with total degree bound $kd$ and translation constant $2^{kd}$ when $|b_i|\le N$. 
- [Basis](Liouville/Basis.lean) constructs the signed Stirling numbers for falling factorials. On the rectangular exponent set the common denominator is $(d!)^k$, a fixed multiple that clears denominators coordinate by coordinate.
- [Uniqueness](Liouville/Uniqueness.lean) proves coefficient uniqueness on the nonnegative integer grid. Doubling one coordinate multiplies a monomial by a power of two. Subtracting a suitable multiple of the original identity kills one unwanted monomial while preserving the target with a nonzero multiplier.
- [Smoothness](Liouville/Smoothness.lean) transfers bounds on the nonconstant binomial coefficients to monomial bounds for the scaled character. The loss depends only on the basis matrix and coordinate degree. The constant coefficient is unrestricted.
- [Trim](Liouville/Trim.lean) uses zero-based boxes with offsets $0\le b_i<q$. Trimming to equal sides $H=\lfloor N/q\rfloor$ changes a bounded average by at most $2k2^k/H$. The full and restricted box alternatives are derived using this estimate.
- [PolynomialSplit](Liouville/PolynomialSplit.lean) rounds those coefficients to an integer polynomial preserving congruences. The remaining polynomial in $z/N$ has bounded coefficients, with explicit size and variation bounds on the unit box. This uses the scaled character after clearing denominators. A constant term can be handled separately.
- [Kernel](Liouville/Kernel.lean) verifies the group algebra of the reduction for a real additive character and a one-parameter subgroup splitting it. It proves the kernel is proper, the conjugated residual lies in it, and the error estimate for freezing on one box and residue class. KernelLift now uses this algebra in the ambient route. The direction, lattice multiple, invariant test and translation Lipschitz bound are explicit parameters.
- [Exceptions](Liouville/Exceptions.lean) proves the bound $E_0=0$, $E_{d+1}=B+BE_d$ on exceptional primes given the horizontal-character alternative and a reduction to at most $B$ lower-dimensional pieces with at most $B$ period exceptions.
- [Subgrid](Liouville/Subgrid.lean) averages exceptional sets piece by piece against prime weights. It also proves the power-to-root estimate for differences of nonnegative statistics. Grid.subgrid combines separate comparisons for correlations and powers of the uniformity statistic. The definition of Comparison keeps the geometric decomposition, peak weight and numerical error budget explicit.
- [Restriction](Liouville/Restriction.lean) proves simultaneous selection from the weighted mean-square error and the mean variation of the test correlation and uniformity statistic. One multiplier costs at most $3\delta$ in correlation and $\delta$ in uniformity. This works for any positive moduli satisfying the hypotheses, including a prime band.
- [Iteration](Liouville/Iteration.lean) iterates the actual restriction $f(n)\mapsto f(pn)$. If each multiplier is between $Q$ and $M$ and $T\le Q^k$, a product in $[T,TM]$ is reached in at most $k$ steps. The finite estimate also accounts for replacing the representative at the bottom by a fixed approximating generator.
- [Return](Liouville/Return.lean) applies the finite estimates on sufficiently large windows and passes to the long-scale limit. The scale is indexed by $a+1$. With tolerance $(a+1)^{-3}$, both quadratic errors are eventually below $(a+1)^{-6}$. At most $2(a+1)$ steps costing $3(a+1)^{-3}$ each contribute $6/(a+1)^2$ in total.
- [Endpoint](Liouville/Endpoint.lean) proves the implication from odd-order cancellation and the existence of the specified models to disjunctivity. The conclusion concerns the actual real number and Mathlib's canonical binary digits.

## Entropy of the remote labels

[Remote](Liouville/Remote.lean) proves a finite inequality under the normalized harmonic sampling law. Let $D$ be a block of $a$ ternary labels, $U,V$ two finite observations and $f(U),g(V)$ two predictions of $D$. Write $E$ for the expected sum of the two Hamming distances. For $0<t\le 1$ we have

$$
H(D)\le H(U)+H(V)-H(U,V)+2\log 2+4at+E\log(1/t).
$$

For the proof, take smoothed priors on $U$ and $V$. Use the $V$ prior and the correction probabilities from Corrections.lean to generate a label block. This gives a label prior and a conditional law of $V$ given that block. Starting from the $U$ prior, generate a label block using the other prediction, then use this conditional law to generate $V$. In the joint probability of the observed pair, keep only the summand for the true label block. Its denominator cancels with the label prior. The two entropy bounds then give the inequality. The observations may be dependent.

[History](Liouville/History.lean) takes $V$ to be $a+2r$ consecutive Liouville signs starting at $n-r$ and $U$ the preceding $p$ signs. Splitting the concatenated word is a bijection, so the joint entropy is exactly that of the longer block. HistoryCode.bound passes the resulting expression to the long-block code in Agreement.lean. These estimates also support the remote entropy argument.

[Conditioning](Liouville/Conditioning.lean) proves the finite conditional entropy inequality by comparing the joint law with the conditional probabilities after forgetting a part of the conditioning word. Zero-probability words are allowed. For adjacent sign windows this yields decreasing entropy increments in any common shift-invariant limit. The entropy profile is also increasing by projection.

[Profile](Liouville/Profile.lean) constructs such a limit along a subsequence of **any** sequence $X_n\to\infty$ on the windows $(X_n,X_n^2]$. It extracts all finite sign-word probabilities together by countable compactness. The harmonic translation estimate gives the same limits for all fixed shifts. The bound $0\le -x\log x\le 2\sqrt x$ on $[0,1]$ handles vanishing probabilities in the entropy limit.

[RemoteRate](Liouville/RemoteRate.lean) takes $h$ to be the infimum of the increments of the limiting sign entropy profile $H$. The limiting mutual information of the two adjacent windows is bounded by $H(a+2r)-(a+2r)h$, uniformly in the length of the preceding window. Lean proves this is $o(a)$ for fixed $r$ and combines it with the error bound for two predictors.

[Past](Liouville/Past.lean) reduces the two predictors to one-site approximation. For any sequence $X_n\to\infty$, past_zero_rate first selects the subsequence using only sign statistics. On that subsequence consider any arrays of ternary labels $d_n(j)$. The remaining hypothesis PastApprox says that for each tolerance and each fixed gap $g\ge 0$, there are a finite length $k$ and a single function of the signs at $j-g-k,\dots,j-g-1$ predicting $d_n(j)$ within that mean error for every sufficiently late sample. The gap-zero predictor supplies the local radius $r$. For site $i$ in the block, the gap $r+i$ predictor ends immediately before the common local window. Padding these predictors to the longest required history and shifting the sampling weights gives both block estimates. Thus for every $\varepsilon>0$ and all sufficiently large fixed $a$, the remote label entropy is eventually at most $a\varepsilon$ on the selected subsequence. The sample cutoff can depend on $a$.

## Maximal truthful labels

[Marks](Liouville/Marks.lean), [MarkLimit](Liouville/MarkLimit.lean) and [Maximal](Liouville/Maximal.lean) construct labels with the one-site property directly, without a measure-theoretic model of the infinite past. The theorem maximal_remote starts with any sequence $X_n\to\infty$. On a subsequence there is a ternary array $D$ satisfying all of the following.

- Every nonzero label tells the true Liouville sign. The codes for positive and negative are 1 and 2, respectively.
- $D$ satisfies PastApprox and has entropy rate zero in the order of limits above.
- For every other truthful array $V$ satisfying PastApprox on that subsequence, the harmonic probability of a site marked by $V$ and missed by $D$ tends to zero.

On windows with convergent sign laws, coverage of every predictable array converges by approximation at gap zero. Two truthful predictable arrays can be merged, since the disagreement of the predicted merge with the true merge is bounded by the sum of the two errors. If $c$ denotes coverage and $d$ the probability of disagreement, then $d(U,V)=2c(U\cup V)-c(U)-c(V)$. Thus arrays approaching the supremum of coverage approach each other. A slow diagonal realizes the supremum and preserves prediction at each fixed gap. Any two maximizers agree up to a vanishing mass of sites.

## Allowing occasional errors

[Almost](Liouville/Almost.lean) and [Robust](Liouville/Robust.lean) strengthen maximality. For a given error allowance $t>0$, let $C(t)$ be the supremum of limiting coverage over arrays with PastApprox whose harmonic probability of an incorrect nonblank mark is eventually at most $t$. Lean proves that $\inf_{t>0} C(t)$ is the maximum coverage of exact arrays. To prove this, merge two nearly optimal arrays. The sum of their error allowances controls the errors of the merge. Comparing its coverage against the supremum for that allowance bounds the disagreement of one array with the corrected version of the other. A diagonal choice of corrected arrays attains the infimum while preserving PastApprox.

For every $\varepsilon>0$ there is a single $\delta>0$ such that every remotely predictable array with eventual error at most $\delta$ has eventual mass less than $\varepsilon$ of sites where it marks a sign and the exact maximizer fails to mark the same sign. The cutoff in the sequence may depend on the array. This is the robust_remote theorem. It allows zero maximal coverage.

## Constructing the remote probability

[Forecast](Liouville/Forecast.lean) and [ConditionalMean](Liouville/ConditionalMean.lean) use finite sign histories from the selected subsequence. For a gap $g$ and history length $k$, group the limiting law on $k+g+1$ signs by its first $k$ coordinates. In each group the predictor is the conditional probability of a positive final sign. Groups of probability zero get value zero. Lean proves the conditional mean minimizes the limiting squared error and that its empirical residual has vanishing correlation uniformly over functions of this fixed history bounded by one.

[GapLoss](Liouville/GapLoss.lean) defines the optimal loss at gap $g$ as the infimum over all finite-history predictors, allowing arbitrary real values. It increases with the gap and is bounded above by one. [RemoteBias](Liouville/RemoteBias.lean) selects near-minimizers taking values in $[0,1]$. The midpoint identity shows that near-minimizers at sufficiently large gaps are close in mean square. A slow diagonal constructs probabilities $A_n(j)$ with three properties.

- Their squared prediction error tends to the supremum of the optimal losses.
- At every fixed gap, finite histories approximate the probabilities to arbitrary accuracy in eventual harmonic mean square.
- The residual of the positive-sign indicator against any bounded function of $A_n$ tends to zero, uniformly for tests bounded by one.

[Calibration](Liouville/Calibration.lean) applies this last estimate to the signed indicator of the two threshold regions. Mark negative when $A_n<\eta$, positive when $1-A_n<\eta$, and otherwise leave blank. The discrepancy between actual and estimated mean errors tends to zero. The estimated risk is at most $\eta$. [ForecastPast](Liouville/ForecastPast.lean) proves PastApprox for the ternary forecasts at continuity points of the limsup of their marked fraction as a function of $\eta$. This monotone function has at most countably many discontinuities. The proof uses a slightly stricter threshold on a finite predictor, so small squared error suffices despite the discontinuity of the marking rule.

[Extraction](Liouville/Extraction.lean) assembles the results. For **any** expanding sequence of harmonic windows, remote_stage extracts a subsequence supporting the real predictor and maximal truthful labels of zero entropy rate. RemoteStage.choose_threshold gives arbitrarily small positive cutoffs such that the forecasts are remotely predictable and the missed-site mass is eventually below any prescribed positive tolerance. These statements have no number-theoretic hypotheses beyond the definition of the signs.

[Residual](Liouville/Residual.lean) perturbs a finite approximation to $A_n$ by a small multiple of a bounded past test and uses optimality of the limiting loss. For each $\varepsilon>0$, at all sufficiently large gaps $g$, for each fixed finite test $P$ of signs ending before $j-g$ with $|P|\le1$, the absolute harmonic average of $(\mathbf 1_{\lambda(j)=1}-A_n(j))P(j)$ is eventually below $\varepsilon$. The cutoff in $n$ can depend on $P$. This does not directly control tests whose histories grow with the sample.

[Margin](Liouville/Margin.lean), [Progressions](Liouville/Progressions.lean) and [AppliedMargin](Liouville/AppliedMargin.lean) apply the missed-site estimate to arithmetic progressions with independent step and harmonic origin. For each step $q$ the unnormalized translation cost is at most $\sum_{i<k}2iq/(X+1)$. The endpoint uses MarginData.bound with the proved calibration and forecast predictability. The orientation is determined by the requested bit. TileLaw derives the progression law and the endpoint verifies the error budget from a common sampling identity.

## Removing the residual from progressions

For each step class, take $q=b_n+Wi$ with $0\le i<L_n$ uniform, $W$ a fixed positive integer, $L_n\to\infty$ and $(b_n+WL_n)/(X_n+1)\to0$. Sample the origin independently with harmonic weights. For a fixed word $w$ let $p_i$ be the probability of its symbol at site $j+iq$. The test is $\prod_i p_i+\prod_i(1-p_i)$. RemoteBias.pair_replace proves that the difference of the test averages for the actual sign indicators and for the remote probabilities goes to zero.

1. [Lags](Liouville/Lags.lean) and [Latest](Liouville/Latest.lean) approximate each earlier residual by a bounded predictor evaluated at the latest site. Products can include repeated earlier sites. Given a tolerance, one gap works for all fixed configurations with a unique latest site that far ahead. The sample cutoff can depend on the configuration.
2. [CubeSample](Liouville/CubeSample.lean) restricts shifts to a lattice with spacing exceeding the gap. Only exact ties can prevent separation. For $d$ directions and $N$ choices per translation, the expected number of ties is $d/N$. This gives a separate averaged cube estimate.
3. [VanDerCorput](Liouville/VanDerCorput.lean) and [Eliminate](Liouville/Eliminate.lean) prove repeated Cauchy–Schwarz by bounding each off-diagonal term. If $N>8/\varepsilon^2$, the translated averages are within $\varepsilon/2$ of the original and all distinct-pair correlations are below $\varepsilon^2/8$ in absolute value, the original average is below $\varepsilon$ in absolute value. Each elimination doubles the residual factors and preserves a unique latest vertex for distinct pairs. Only finitely many fixed tests are used at each stage.
4. [StepBox](Liouville/StepBox.lean) and [LinearForms](Liouville/LinearForms.lean) implement the two translations on the harmonic origin and the interval index. For each nonzero offset $v$, choose an integer $u$ with $K+vWu=0$. Translation by $(Ka,ua)$ then fixes the factor at that offset. Lean proves the boundary estimates and cancellation for arbitrary bounded inputs, which may vary with the sample.
5. [Recenter](Liouville/Recenter.lean) puts the residual at any chosen word site. [Replacement](Liouville/Replacement.lean) changes one factor at a time and adds the word and complement estimates. [StepMixture](Liouville/StepMixture.lean) permits a fixed finite number of classes with varying nonnegative weights summing to one. The endpoint applies this theorem before the tile comparison.

The uniformity estimate and a suitable inverse theorem are still required. WindowModel now budgets $\varepsilon/2$ for each of the two band losses, $\varepsilon/2$ for residual replacement and $\varepsilon/2$ for the tile estimate. Its dense field concerns only arithmetic weights, and its family field supplies the admissible inverse tests.

## Selecting prime differences

[PrimeScales.select](Liouville/PrimeSelection.lean) proves a finite statement about the actual signs. Write $F(n,p)$ for the indicator of the word or its complement along the progression starting at $n$ with difference $p$. For positive $\varepsilon$ and a family satisfying PrimeScales, some band of distinct primes in $(2^j,2^{j+1}]$ satisfies
$$
\mathbb E_p\mathbb E_n F(n,p)\le \mathbb E_n F(n,1)+\varepsilon,
$$
where the origin has harmonic weights on $(X,X^2]$. The abstract prime lists can be subsets of their intervals. The application below uses every prime in the interval. The theorem uses no Chowla input and no estimate comparing prime and dense differences.

- [PeriodicBook](Liouville/PeriodicBook.lean) assigns a positive probability to each block of $B$ signs conditional on the origin modulo $M$. The cost is the mean negative log probability of the observed block. Mixing with the uniform distribution caps each price at $B+1$. Two translated copies then encode a block of length $2B$.
- [BandGame](Liouville/BandGame.lean) and [Decrement](Liouville/Decrement.lean) multiply the probabilities by $\prod_p(1+tZ_p)$ and renormalize. For each fixed block the tests are centered in the individual residues. The Chinese remainder theorem gives mean normalizer one over a full period, even with the old conditioning. If $d$ is the mean score per prime, setting $t=d/4$ gives the following bound for the infimum cost $H$ at fixed $X$, with $N$ primes and new modulus $M'=M\prod_p p$.
$$
H(M',2B)+7+Nd^2/4\le 2(H(M,B)+7).
$$
- [ResidueTest](Liouville/ResidueTest.lean) realizes the scores on $B=4kP$ signs for $P=2^j$. It sums $(1-p\mathbf1_{p\mid n+t})F(n+t,p)$ over $0\le t<P$ and divides by $2P$. [PrimeSubstitution](Liouville/PrimeSubstitution.lean) uses $F(pm,p)=F(m,1)$. The unnormalized endpoint loss is bounded by $p$, so the largest band must be small relative to the harmonic mass at the chosen tolerance.
- [PrimeScore](Liouville/PrimeScore.lean) bounds the prime average by the unit-step average plus $\varepsilon/2+2d$. Under $P\le CjN$, the potential $32C(H+7)/P$ drops by at least $(2d)^2/j$. The initial potential is at most $32C(4k+7)$. The required number of dyadic blocks of indices is explicit in PrimeScales.budget.

### All sufficiently large windows

[FullBand](Liouville/FullBand.lean) enumerates all primes in $(P,2P]$ and shows that the product with the old modulus $P\#$ is exactly $(2P)\#$. [ScaleBounds](Liouville/ScaleBounds.lean) proves that if $2^n\le X$, then the harmonic mass on $(X,X^2]$ is at least $n/2$, by adding $n$ disjoint intervals with endpoint ratio two. Taking $n=DP$ with $D\ge 12k+8$ and $D\varepsilon\ge 16$ controls all four scale errors. The period estimate uses Mathlib's $m\#\le 4^m$.

[DyadicSelection](Liouville/DyadicSelection.lean) constructs PrimeScales from DyadicCount, derived below from prime number theorem inputs. For every nonempty word and positive tolerance, prime_step supplies positive integers $D,R$ such that for every sufficiently large $X$ some $P=2^j$ satisfies
$$
2^{DP}\le X < 2^{D(2P)^R},\qquad
\mathbb E_{P<p\le 2P}\mathbb E_n F(n,p)
\le \mathbb E_n F(n,1)+\varepsilon.
$$
The prime interval is nonempty. The proof takes the greatest starting index $s$ for which $2^{D2^{sR}}\le X$, with $R$ equal to two raised to the number of blocks. Band selection gives $s\le j<sR$. Maximality gives the strict upper bound on $X$.

The endpoint uses selected_good to fix one function $P(X)$ satisfying the displayed estimates and nonemptiness for all sufficiently large windows. GoodPath.grows proves $P(X)\to\infty$. GoodPath retains the size bounds without requiring the chosen widths to be powers of two. WindowModel.dense supplies a uniformity estimate for a fixed modulus. Lean constructs the progression mixture and verifies its exact score. The comparison of the two sign averages follows in Lean.

## From cyclic uniformity to dense differences

[CyclicMean](Liouville/CyclicMean.lean) and [CyclicForms](Liouville/CyclicForms.lean) give a generalized von Neumann inequality over any finite commutative ring. For real $f$ and inputs $|b_i|\le 1$, define
$$
C_0(f)=\mathbb E_q f(q),\qquad C_{d+1}(f)=\mathbb E_h C_d(q\mapsto f(q)f(q+h)).
$$
For $d\ge 1$ this is the $2^d$ power of the Gowers norm. Lean proves
$$
\left(\mathbb E_{a,q} f(q)\prod_{i\in S} b_i(a+v_i q)\right)^{2^{|S|}}\le C_{|S|}(f).
$$
The substitution $a\mapsto a-v_i q$ fixes one factor. Cauchy–Schwarz removes it and differencing preserves the form of all other factors. This works without a bound on $f$ or a primality requirement on the modulus.

[CyclicInterval](Liouville/CyclicInterval.lean) uses $\mathbb Z/N\mathbb Z$ with $N\ge kM$. The cutoff on the factor at site zero restricts $a$ to $[0,M)$, and zero extension restricts $q$ to $[0,M)$. The largest evaluated site is less than $kM$. For probability weights on the differences $M+1+q$, the exact SmallCube condition is
$$
 C_k(\widetilde f)\le (\delta M/N^2)^{2^k},
$$
where $f$ is the signed difference of the two mass functions and the tilde denotes extension by zero. Lean then bounds the unnormalized double sum for each product by $\delta M$ in absolute value.

[CyclicTransfer](Liouville/CyclicTransfer.lean) applies this twice to the word and its complement. [DenseWeights](Liouville/DenseWeights.lean) uses the uniform measure on differences coprime to $W$ minus the uniform measure on prime differences. Their difference has total absolute mass at most two. Averaging over the harmonic origin gives a one-sided comparison with error $2\delta+\eta$ whenever $4M/(X+1)\le\eta\,\mathrm{mass}(X,X^2)$. The latter holds eventually on every GoodPath. The endpoint applies a version with an extra allowance for normalizing the two weights.

## Normalization and the progression mixture

[ReducedClasses](Liouville/ReducedClasses.lean) writes $q=i+Wj$ for $0\le i<W$ and $0\le j<L_i$, where $L_i=\lfloor(M+W-1-i)/W\rfloor$. Each admissible class has weight $L_i$ divided by the total number of admissible differences, and each other class has weight zero. The proof covers partial classes. At least one class is admissible for $M\ge W$. [ReducedMixture](Liouville/ReducedMixture.lean) proves that all $L_i$ tend to infinity on a GoodPath and that the endpoints divided by $X+1$ tend to zero. It builds a StepMixture with the exact average over differences coprime to $W$, then proves replacement by the remote predictor on this average. The uniform fallback weights on windows with $M<W$ do not affect any limiting statement.

For $n=M+1+q$, let $a(q)$ be the probability mass on prime differences and $b(q)=\Lambda(n)/M$. [MangoldtWeights](Liouville/MangoldtWeights.lean) uses the lower bound $b(q)\ge(1-t)a(q)$ for large $M$, since on primes $\log n\ge\log M$. The prime number theorem gives both this lower bound and $\sum b\le 1+t$. The pointwise inequality
$$
|a-b|\le b-a+2ta
$$
gives total absolute error at most $3t$, including all higher prime powers. [PeriodicWeights](Liouville/PeriodicWeights.lean) bounds the total absolute error between the probability mass on admissible differences and $\rho_W(n)/M$ by $W^2/(\varphi(W)M)$, where $\rho_W(n)=\mathbf1_{(n,W)=1}W/\varphi(W)$.

[ModelTransfer](Liouville/ModelTransfer.lean) uses SmallCube on the zero extension of
$$
 g(q)=(\rho_W(M+1+q)-\Lambda(M+1+q))/M,\qquad 0\le q<M.
$$
The auxiliary model_transfer theorem accepts a cyclic bound directly on this band. The endpoint instead uses [InitialCube](Liouville/InitialCube.lean) to subtract the initial sums up to $M$ and $2M$. A cutoff in the factor at site zero restricts both sums to the same $M$ translates of the harmonic origin. For each initial interval $[1,L]$, the two products cost at most $2\delta L^2$ before normalization. The two bounds add to $10\delta M^2$. After dividing by $M^2$ and allowing $2\delta$ for normalization, the comparison error is $12\delta+\eta$. The endpoint takes $\delta=\varepsilon/48$ and $\eta=\varepsilon/4$.

[IntervalNorm](Liouville/IntervalNorm.lean) proves the scaling rule for real cubes and the upper bound one for the cube of an indicator. WindowModel.dense now asks for the following interval uniformity estimate for all sufficiently large $L$. There is a cyclic group of order $kL\le N\le 20kL$ on which
$$
 C_k(\widetilde{\rho_W-\Lambda})\le
 (\delta/(20k)^2)^{2^k} C_k(\widetilde{\mathbf1_{[1,L]}}).
$$
Both arrays are indexed by $q=0,\ldots,L-1$ with argument $1+q$, then extended by zero. Homogeneity gives the needed SmallCube bound for the discrepancy divided by $L$. The intended source is [Tao and Teräväinen, Theorem 1.4](https://arxiv.org/abs/2107.02158) with a sufficiently large fixed primorial. The literature result and the choice of modulus compatible with all remaining model data have not been formalized. No uniformity of normalized probability masses or translated bands is assumed by the endpoint.

## Tile comparison with an extra Cauchy–Schwarz step

The proof uses a different degree from the draft. Here $k$ denotes the word length. The residual is measured in $U^k$, allowing the inverse theorem to produce degree $k-1$. The draft targets degree $2\lfloor k/2\rfloor-2$ using Fourier approximations to two cutoffs. The subsequent count argument in setup.tex is formulated for an arbitrary fixed degree, with its own cube dimension one larger than that degree. A full construction of the limiting model with the new degree remains to be checked.

1. [TileForms](Liouville/TileForms.lean) singles out site $a$ in a progression with origin $x$ and difference $q$. Change variables to $y=x+aq$ over a prime cyclic group of order $N\ge k$. For $i\ne a$ the input at $y+(i-a)q$ is a bounded function of $q+(i-a)^{-1}y$. Put the arbitrary bounded difference weight in slot $a$ with slope zero. The generalized von Neumann inequality now has $k$ bounded inputs and a residual depending only on $y$. Telescoping over all sites costs at most $k\delta$ when each residual has cyclic $U^k$ norm at most $\delta$.
2. [TileEmbedding](Liouville/TileEmbedding.lean) extends each site factor by zero outside the tile of length $T$. The origin factor vanishes outside the tile and $T+2kM\le N$ prevents wraparound. Take the difference weight to be the indicator of the integers in $(M,2M]$ coprime to $W$. [TilePair](Liouville/TilePair.lean) applies the estimate to the word and complement. The error for the unnormalized count inside one tile is at most $2k\delta N^2$.
3. [TileEdge](Liouville/TileEdge.lean) charges at most $2kM$ origins per admissible difference for crossings. [TileHarmonic](Liouville/TileHarmonic.lean) starts tiles at $X+1$ and bounds the excess in every prefix by the length of a single tile. Summation by parts then costs at most $T/(X+1)$ before harmonic normalization.
4. [TileControl](Liouville/TileControl.lean) and [TileScale](Liouville/TileScale.lean) combine these estimates. For a total tile tolerance $e=\varepsilon/2$, take $T=BM$ and require $N\le CT$. The conditions $B\ge 2k$, $Be\ge8k$ and $16k\delta C^2BW\le e$ suffice eventually. Lean proves such $B,\delta>0$ exist for every fixed positive $C$. The inverse input supplies a compatible prime order. The partition argument below derives the small residual.
5. [TileLaw](Liouville/TileLaw.lean) uses one sampling identity for the joint law of the sites. It derives the test of the projected array and constructs the ProgressionLaw used for margin control. WindowModel.comparison proves the translation bound for any fixed positive slack from GoodPath. Lean now constructs TileData from a family of inverse tests.

## Constructing the projections and samples

[TilePartition](Liouville/TilePartition.lean) partitions the positions of a tile by the Boolean vectors returned by a list of tests. The projected probability is the arithmetic mean on the cell containing the site. Lean proves orthogonality to every cell-constant function, the least-squares property and the range bound $[0,1]$. [Refine](Liouville/Refine.lean) uses an indicator with unnormalized absolute correlation at least $cT$ against the residual. Adding or subtracting $c$ times that indicator improves the squared error by at least $c^2 T$. The new conditional mean does at least as well. Any depth $L$ with $Lc^2>1$ therefore suffices. [TileAssembly](Liouville/TileAssembly.lean) makes a common choice of modulus for all tiles of a window, selects the lists and assembles the projected array.

[DrawRows](Liouville/DrawRows.lean) uses the finite product of the step offsets and the harmonic origins. It constructs all row weights and proves the joint sampling identity for every test of the sites. [Frozen](Liouville/Frozen.lean) uses the larger of $X$ and 2 and the larger of $P$ and $W$ to define samples even on the finite initial segment where the usual measures might be empty. These changes disappear eventually. [SiteMean](Liouville/SiteMean.lean) proves that summing a bounded statistic over the sampled sites differs from $k$ times its harmonic average by a quantity tending to zero. It allows the statistic to change with the window.

## Finite coverage argument

[Threshold](Liouville/Threshold.lean) and [Retention](Liouville/Retention.lean) give a finite coverage argument. The endpoint no longer uses the auxiliary BiasLaw. It works with a sequence of finite samples at one fixed scale, so the coverage estimate needs no second weak limit.

For each site $i$, write $p_i$ for the probability of a match given the tile cell and $a_i$ for the corresponding probability given the remote past. The remote label is match, mismatch or blank. A site is retained when $p_i<\tau$ and the label says mismatch, or $1-p_i<\tau$ and the label says match. Let $K$ count retained sites. Let $M$ count the corresponding tests with $a_i$ in place of $p_i$, threshold $\eta$, and the required label missing or wrong.

If every factor is at least $\tau$, their product is at least $\tau^k$. Otherwise at least one site passes the threshold test. Apply this to both products. When $p_i<\tau$ but the label fails, either $a_i<\eta$ or $\tau+(a_i-p_i)\ge\eta$. The same argument works at the other end. Summing gives

$$
2\le \frac{\mathbb E\Psi}{\tau^k}+\mathbb EK+\mathbb EM+
\frac{2k\tau+\mathbb E\sum_i (\mathbf 1_{p_i<\tau}-\mathbf 1_{1-p_i<\tau})(a_i-p_i)}{\eta}.
$$

The signed term sums to zero on each full tile by orthogonality, since the threshold multiplier is a function of the projected probability. Summation by parts and the site translation estimate show that its sampled mean tends to zero. The auxiliary reference-measure estimate in [Cells](Liouville/Cells.lean) is no longer needed in the endpoint.

For the missing-word theorem, the remote error tolerance is $r/(8k)$, the slack is $r/8$ and the leakage budget is $r/4$. The threshold selection lemma supplies $\eta$. Lean chooses $\tau=\min(r\eta/(16k),1/4)$ and $\varepsilon=r\tau^k/16$. The tile forecast marks the predicted sign only at probabilities below $\tau$ or above $1-\tau$. Retain a mark exactly when it agrees with the truthful remote label. The same signed drift estimate controls the total probability of discarded predictions.

## Earlier literature hypotheses in the core library

The following inputs are explicit theorem arguments. The first two in Moments.lean concern normalized harmonic averages over $X<n\le X^2$ with distinct fixed offsets.

- OddInput is the odd logarithmic Chowla theorem of [Tao and Teräväinen](https://doi.org/10.1215/00127094-2019-0002), including the classical one-site case.
- PairInput is [Tao's logarithmically averaged two-point theorem](https://doi.org/10.1017/fmp.2016.6). It is used for triples.
- PrimeAsymptotics in MangoldtWeights.lean contains the prime number theorem limits $\log(M)(\pi(2M)-\pi(M))/M\to 1$ and $\sum_{M<n\le 2M}\Lambda(n)/M\to 1$. Lean derives DyadicCount from the first limit with $C=2\log 2$. The endpoint uses OddInput and PrimeAsymptotics.

FirstInputs.dense is intended to follow from the Tao–Teräväinen uniformity theorem above. FirstInputs.inverse is intended to use the [Green–Tao–Ziegler inverse theorem](https://arxiv.org/abs/1009.3998) and its indicator formulation. The type TestClass is a parameter describing a property of families of indicator tests. A concrete nilsequence approximation property must be chosen and justified in both stages. The Lean statements do not automatically identify an arbitrary TestClass with a literature result.
