# A finite argument for the class-two obstruction

This is the argument checked in [CentralSpeed](Liouville/CentralSpeed.lean) and [CentralObstruction](Liouville/CentralObstruction.lean). Its starting assumptions are coordinate estimates on the lifted cells. See [the logarithmic change of variable](LOG-MESH.md) for the proof that supplies those estimates and [the external geometry inputs](LITERATURE.md) for its assumptions.

## A counting lemma

Let finitely many intervals $I_i=[s_i,t_i]$ have disjoint interiors, $|s_i|\le 1$, and total length greater than $24\varepsilon$, where $0<\varepsilon\le 1$. Suppose
$$
 f(t)=Ut+g(t),\qquad |g(t)-g(s)|\le L|t-s|,
 \qquad |f(t)-z_i|\le\varepsilon\quad (t\in I_i)
$$
for integers $z_i$ constant on each cell. Then $|U|\le\max(1,2L)$.

Indeed, suppose $|U|>\max(1,2L)$. The largest and smallest labels differ by at most $2(|U|+L)+2\varepsilon$, by comparing the corresponding left endpoints. Thus there are at most $6|U|$ labels. For a single label compare the leftmost and rightmost endpoints with that label. Their separation is at most $2\varepsilon/(|U|-L)\le 4\varepsilon/|U|$. This bounds the sum of lengths for that label. Summing gives the contradiction. See [DriftLabels](Liouville/DriftLabels.lean).

## The central coordinate

Fix one of the selected windows, translated to local time $t$, with occupied length greater than $\tau>0$. Write $a(t)\in\mathbb R^b$ for the horizontal path, $d=a'$, and $w$ for the common horizontal velocity of the selected color. Let $[a,d]=a^\top Jd$ be one nonzero scalar commutator coordinate, with denominators cleared so $J$ is integral. On each occupied cell a fixed $\ell_i\in\mathbb Z^b$ gives $b_i(t)=a(t)+\ell_i$. Assume uniform componentwise bounds by $K$ for $J,b_i,d-w$, and
$$
 |z'(t)-[a(t),d(t)]/2-[\ell_i,d(t)]-c|\le K.
$$
Assume $d-w$ and $P=z'+[a,d]/2-c$ are polynomials of bounded degree in $Y(\exp(t/Y)-1)$. These are the hypotheses in [CentralForm](Liouville/CentralForm.lean), where the field named z denotes the derivative $z'$.

By interpolation and the mean value theorem $a(t)-wt$ is uniformly Lipschitz on $[-2,2]$. The central identity gives
$$
 |P(t)-b_i(t)^\top Jw|\le C_0,\qquad C_0=K+b^2K^3.
$$
Let $T=\|Jw\|_\infty$. If $T$ is below a fixed threshold, any nonzero row of $J$ gives a bounded nonzero integral character of bounded speed. Otherwise set $v=Jw/T$, $B=P/T$. On occupied cells,
$$
 |v\cdot b_i(t)-B(t)|\le C_0/T.
$$
For $T\ge C_0$ we have $|B|\le 1+bK$ there, hence a uniform Lipschitz bound on $[-2,2]$ by the checked interpolation theorem. All these estimates use a sufficiently fine mesh. See [CentralTrack](Liouville/CentralTrack.lean) and [CentralTube](Liouville/CentralTube.lean).

## Rational approximation and the fixed character

Choose $0<\varepsilon\le1$ with $24\varepsilon<\tau$ and an integer $N\ge2$ with $bK/N\le\varepsilon/2$. Two of the $N^b+1$ points $jv\bmod1$, $0\le j\le N^b$, lie in a common box of side $1/N$. Subtracting gives
$$
 1\le q\le N^b,\qquad \|m-qv\|_\infty\le 1/N,\qquad m\in\mathbb Z^b.
$$
Since $\|v\|_\infty=1$, we have $m\ne0$ and $\|m\|_\infty\le N^b+1$. Take the threshold for $T$ to be $2N^b C_0/\varepsilon$. On each occupied cell,
$$
 |m\cdot a(t)-qB(t)+m\cdot\ell_i|
 \le bK/N+qC_0/T\le\varepsilon.
$$
Apply the counting lemma to $f=m\cdot a-qB$ with labels $-m\cdot\ell_i$. The speed is $m\cdot w$, and the Lipschitz bound for the remainder is uniform because $m,q$ are bounded. This proves the required speed bound. See [DriftApprox](Liouville/DriftApprox.lean), [DriftPhase](Liouville/DriftPhase.lean) and [DriftTube](Liouville/DriftTube.lean).

Only one occupied window was needed to bound the speed. The velocity $w$ is common to all selected windows, so the same character works on every one of them. There are only finitely many candidates for $m$, giving a fixed nonzero character along an unbounded sequence of scales. Applying the horizontal derivative estimate on each fixed enlargement now bounds its oscillation there.

Finally, [HorizontalTransfer](Liouville/HorizontalTransfer.lean) clears a fixed denominator and subtracts the floor of the constant term from the bounded part, adding it to the integer-valued polynomial. [HorizontalExclusion](Liouville/HorizontalExclusion.lean) derives a contradiction under the explicit comparison and exclusion hypotheses.
