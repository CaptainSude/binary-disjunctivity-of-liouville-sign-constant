# The local tower theorem

The core proof is [Model.Sequence.local_tower](Liouville/LocalTower.lean). With the stated external inputs, [Literature.local_tower](Liouville/TowerLiterature.lean) needs only the geometric sequence. See the [printed hypotheses and axiom lists](literature-audit.txt).

## Statement in the checked conventions

Fix a group, a lattice, a polynomial path group and a coordinate model as in [Tower.Model](Liouville/TowerModel.lean). This includes the path-system rules for lattice membership and dilation, a common degree bound, injective coordinates with bounded products and inverses on boxes, two-step coordinate laws and the integral forms for the conjugation test. [RigidCornerModel](Liouville/RigidCornerModel.lean) constructs such a model from horizontal and central coordinates with the indicated laws. It is a separate task to instantiate this model on the quotient of a given nilmanifold.

Consider a [sequence](Liouville/TowerSequence.lean) of finite input graphs with the following properties.

* $Y$ is a positive integer eventually tending to infinity. The vertices are 1-separated and lie in $[Y/2,2Y]$. The prime band $Q=[p,2p)\cap\mathbb P$ eventually contains all primes in that range and no others. The parameter $p$ tends to infinity and eventually dominates every fixed power of $\log Y$. We require $p^3\le Y$ and $p^{10}\le L$ eventually.
* A vertex $x$ carries a path $g_x$. Each edge $i$ from $x$ to $y$ has labels $r<s$ from $Q$, with $|rx-sy|\le p/10$. The tuple $(x,y,r,s)$ determines the edge. For some fixed $\delta>0$, each graph has at least $\delta Y |Q|^2$ edges. The application must supply this ordered graph.
* Each edge has $g_x(st)=e_i(t)g_y(rt)\gamma_i(t)$, with $\gamma_i$ in the path group and integral on $\mathbb Z$. The coordinates of $e_i$ are bounded uniformly on $|st/L-x|\le1$.
* For every fixed natural bound $B$, all vertices eventually pass the [horizontal exclusion test](Liouville/RigidWindow.lean) at scale $L$. This uses the finite list of nonzero integral forms arising from conjugation. Full exclusion of every bounded nontrivial horizontal character implies the required finite-list exclusions after enlarging the bound.

Then one can choose a **single sequence** of positive integer spacings $M$, vertex corrections $\eta_x$ integral on $\mathbb Z$, and subsets of the original edges such that for every fixed natural $s$, eventually $M\ge Y^s$. For some fixed $\delta'>0$, eventually at least $\delta'Y|Q|^2$ edges satisfy
$$
 (g_x\eta_x)(st)=e_i(t)(g_y\eta_y)(rt)\gamma_i^*(t),
 \qquad \gamma_i^*(M^{-1}\mathbb Z)\subseteq\Gamma .
$$
The left error on each retained edge is unchanged.

## How the proof fits together

1. [TowerExpander](Liouville/TowerExpander.lean) absorbs the power-saving error in Pilatte's tuple estimate using the dyadic prime count. [TowerExpansion](Liouville/TowerExpansion.lean) transfers the tuple count to inner and crossing edge bounds.
2. [TowerScreened](Liouville/TowerScreened.lean) selects the excluded primes and removes the affected edges. [TowerScreenPlan](Liouville/TowerScreenPlan.lean) bounds the density loss and constructs a plan at every subsequent state. The constants for the coordinate bounds are chosen before discarding primes.
3. [TowerStages](Liouville/TowerStages.lean) and [TowerStageLaws](Liouville/TowerStageLaws.lean) construct the sequence of relations and prove the propagation laws. [TowerScreen](Liouville/TowerScreen.lean) closes the triangle and square tests. [TowerChoices](Liouville/TowerChoices.lean) proves that one polynomial lower bound on $|Q|$ in the iteration count suffices.
4. [TowerEventual](Liouville/TowerEventual.lean) takes $T=(\lfloor\log_2 Y\rfloor+1)^2$. The [height estimates](Liouville/TowerHeight.lean) give $2^T\ge Y^s$ eventually for each $s$. All required powers of $T$ fit inside the available prime count. The finite theorem is [Scenario.lift](Liouville/TowerScenario.lean).
5. [TowerAlignment](Liouville/TowerAlignment.lean) discards a finite prefix and records exactly how the resulting graph sequence sits inside the original one. [LocalTower](Liouville/LocalTower.lean) returns to the original indices. [TowerRescale](Liouville/TowerRescale.lean) checks the lattice relation after replacing $t$ by $t/M$.

The [initial graph construction](INITIAL-GRAPH.md) supplies the paths, edges and horizontal exclusion. The [coefficient theorem](COEFFICIENTS.md) uses the lift for rational coefficient removal.
