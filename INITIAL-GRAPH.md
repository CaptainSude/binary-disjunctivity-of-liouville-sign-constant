# From correlated windows to an initial graph

[Launch.initial_geometry](Liouville/LaunchFinish.lean) proves [NilCatalog.InitialGeometry](Liouville/NilCatalogInitial.lean) from the prime-counting asymptotics and three [local inputs](Liouville/LaunchLocal.lean). Their precise external status is recorded in [sections 9–11 of the literature notes](LITERATURE.md). The proof applies the local sieve to a common bounded weight inside each cell and deduces the density of the resulting graph. All the transfers below are checked in Lean.

## Keep the order of the choices

The full-group sieve is applied at a fixed accuracy. It returns a degree bound for comparisons, a threshold for the lower-dimensional alternative, a finite list of lower-dimensional charts and an integer $k$. [Launch.make](Liouville/LaunchMake.lean) then chooses the class-two quotient chart for the larger of the input and output degrees. This order allows the path group to contain the projected correction polynomials.

An integer start $x$ represents the window $(x,x+H]$. [Launch.present](Liouville/LaunchPolynomial.lean) translates the path and the periodic mask to the absolute variable. A nonzero horizontal character with a decomposition into a bounded polynomial and an integer-valued polynomial would give a lower-dimensional approximation at accuracy $\eta/4$. The [mask calculation](Liouville/LaunchPeriods.lean), [triangle inequality over a finite sum](Liouville/LaunchMixture.lean) and [horizontal exclusion](Liouville/LaunchHorizontal.lean) turn that approximation into a lower-dimensional correlation. [Launch.guarding](Liouville/LaunchGuard.lean) puts all these tests into a countable family before the sequence of clean windows is chosen. For each fixed character and bounds, its tests are eventually excluded on every surviving window.

## Pass to the divided windows

Write $Y=X/(100H)$, $q$ for the fixed period and $\mathcal P=[P,2P)\cap\mathbb P$. The [prime selection](Liouville/SpectrumPackets.lean) is used with upper exponent $1/10$. The [limits](Liouville/LaunchLimits.lean) give $P^{10}\le H$ eventually. The prime count tends to infinity.

The [trimming lemma](Liouville/LaunchTrim.lean) drops the first site, leaving at most $Y$ vertices and at least $\eta\delta Y|\mathcal P|$ selected pairs. The [residue calculation](Liouville/LaunchMask.lean) and [pigeonhole step](Liouville/LaunchStageBuild.lean) retain at least $\alpha Y|\mathcal P|$ pairs with a single residue, where $\alpha=\eta\delta/q$. Thus all the remaining divided sums use the same weight, the Liouville sign times a residue indicator.

Group $(x,s)$ by the integer $j=\lfloor Px/(Hs)\rfloor$. Each cell contains at most one pair with any given prime, by [spacing](Liouville/LaunchBins.lean). The common integer window starts at $x_j=\lfloor jH/P\rfloor$ and has length $N=\lceil2H/P\rceil+2$. [Launch.interval](Liouville/LaunchInterval.lean) proves containment and the lower length bound $N/10$ for the divided sums. [Launch.hit_scaled](Liouville/LaunchCompare.lean) gives the required correlation threshold $\eta/(40q)$ relative to this common length.

## Count exceptions at the right scale

For $B=\lfloor X/(4P)\rfloor$ every occupied cell satisfies $B\le x_j<16B$. The [scale transfer](Liouville/LaunchScales.lean) preserves the hypotheses on both logarithmic ratios for ambient lengths $2^s B$ and window lengths $N$. Split the cells into the four resulting dyadic intervals and then into 500 residue classes of $j$. Within each class the starts are separated by at least $100N$. On each such collection the lower-dimensional induction hypothesis applies to every test in the finite sieve menu. The [exception count](Liouville/LaunchRare.lean) gives at most $\alpha Y/4$ bad indices eventually. This uses the induction at the actual smaller scale and requires no global nilsequence estimate at that scale as an extra assumption.

## Count links and recover the graph

In each good cell every $k+1$ pairs contain two comparable polynomial paths. The [projection](Liouville/LaunchCompare.lean) takes the exact identity to the quotient, preserving integrality of the right factor and the required bound on the left factor on an enlarged window. Orient each comparison by prime size. Distinct primes enforce a strict ordering.

For a cell of $n\ge 2k$ pairs, [Launch.dense_linear](Liouville/LaunchDense.lean) proves $n^2\le32k$ times the number of directed links. [Launch.count](Liouville/LaunchCount.lean) sums a weaker bound over all cells, accounting for small and exceptional cells. [Launch.plentiful](Liouville/LaunchEdges.lean) proves the final edge count is at least

$$
\frac{(\alpha/1000)^2}{2(16k)^2}\,\lceil Y\rceil\,|\mathcal P|^2.
$$

The [network](Liouville/LaunchNetwork.lean) has vertices $x/(100H)$ and the integer label is recovered exactly by multiplying by $100H$ and taking the floor. The [tail construction](Liouville/LaunchAssemble.lean) enforces all finite conditions at every index, with eventual exclusion for each fixed character. In the nonabelian case it keeps the commutator matrix. In the abelian case it retains the original torus samples at level $\eta/2$. [Scheme.initial](Liouville/LaunchInitial.lean) gives the graph required by the [local tower](LOCAL-TOWER.md) and the [logarithmic mesh](LOG-MESH.md).
