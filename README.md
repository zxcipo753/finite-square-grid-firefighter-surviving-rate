# The Asymptotic Surviving Rate of the Finite Square Grid is 5/8

**Peiwei Wu, [Qian Peng](https://orcid.org/0009-0009-2486-2485)**<br>
Sole corresponding author · Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)<br>
[Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25696858) · [Concept DOI](https://doi.org/10.5281/zenodo.25695187) · [Lean statements](GridChallenge.lean) · [Proofs](Grid.lean)

A single fire starts at a known vertex $o$ of the finite square grid $P_n\square P_n$. In each round one firefighter may permanently protect at most one unburnt vertex. The fire then spreads simultaneously from all burning vertices to their unprotected neighbours. Burning is permanent. Let $S(o)$ be the largest number of vertices that never burn, including protected vertices.

Write $N=n-1$ and order the distances in edges from $o$ to the four sides as $a\le b\le c=N-b\le d=N-a$. For **every** $n\ge 2$ and every source, Theorem 1 gives

$$
B\le S(o)\le B+5(n-1),\qquad B=nd-b(c+1).
$$

The firefighter optimizes separately for each source. Corollary 2 bounds the uniform mean of the optimal saved fraction for every $n\ge2$ and gives its limit.

$$
\rho(n)=\frac{1}{n^4}\sum_o S(o),\qquad
\left|\rho(n)-\frac58\right|\le\frac7n,\qquad
\lim_{n\to\infty}\rho(n)=\frac58.
$$

The two factors of $n^2$ in the denominator count the possible sources and the vertices whose survival is measured.

## Why later ignitions matter

For the same finite grid, uniform source and one firefighter, [Gavenčiak, Kratochvíl and Prałat](https://doi.org/10.1016/j.disc.2014.06.020) proved $5/8+o(1)\le\rho(n)\le67243/105300+o(1)$ in Theorem 1. Their [Conjecture 2](https://arxiv.org/abs/1305.7076) predicts the lower endpoint as the limit. Their Lemma 7 bounds the number of vertices at distance $t$ still unburnt at time $t$ by $t$ for $t\ge1$. Those vertices can still burn later.

Wu and Peng adapt the wall in §2.1 of that paper to obtain $B$. For the upper bound they track runs of missed sites across successive layers and count later ignitions along return paths. This bounds the advantage of any legal play over $B$ by $5(n-1)$ at each source. Averaging gives the conjectured limit with an explicit finite-size error. Graph theorists studying firefighting and extremal strategies on grids can use the pointwise estimate to compare ignition locations before taking any average. Lean assumes no bound or conjecture from the earlier paper. Novelty and priority remain unassessed.

## From a grid vertex to a legal play

- A source is a pair of elements of `Fin n`. Fold each source coordinate towards the nearer endpoint, sort the two distances and take their complements to obtain $a,b,c,d$. The [coordinate map](Grid/Coordinates.lean) translates, reflects and, when needed, swaps axes to send the source to the origin of $[-a,d]\times[-b,c]$ in the integer lattice. Adjacent sites differ by one unit in exactly one coordinate.
- [The game](Grid/Game.lean) assigns a natural number to each site. Zero means no protection. A positive stamp must be on the board, unique for its round, and assigned to a vertex unburnt after the preceding spread. Missing rounds are idle. For a fixed source, even a strategy that responds to previous rounds produces such a schedule. Conversely the schedule specifies all moves.
- `Burns` starts with just the origin. Each spread retains the burning sites and adds all allowed neighbours still unprotected after the move. `saved` tests **every** round. The attainable counts lie in a finite interval, and idling gives a witness. Thus `optimum` is a maximum. The time variable has no upper cutoff.

## The seven numbered results

[The comparison configuration](comparator.json) selects 24 theorems and no separate definitions. The tables follow its order. Eight declarations cover the seven numbered results because Corollary 2 has a finite estimate and a limit. Twelve supporting results and four witnesses follow. Indices, times and lengths are natural numbers. The bounds on counts use signed integers. The rate and its limit are real.

| Paper | Declaration | What the statement gives |
| --- | --- | --- |
| Theorem 1 | [`Grid.pointwise`](Grid/Pointwise.lean#L147) | Both bounds above for each $n\ge2$ and each of the $n^2$ sources. |
| Corollary 2 | [`Grid.rate_bound`](Grid/Rate.lean#L39) | Absolute error at most $7/n$ for every $n\ge2$. |
| Corollary 2 | [`Grid.rate_limit`](Grid/Rate.lean#L51) | Convergence to $5/8$ along the natural numbers. The values at 0 and 1 play no role. |
| Lemma 3 | [`Grid.lemma3`](Grid/Results.lean#L30) | For every legal plan and radius $t\ge0$, every closed arc between adjacent axes has a clear site. The two shadow prefixes on each such arc have total length at most $t$. The full shadow count is $A_t+f_t=t-Q_t-K_t-W_t$, with $f_t\ge0$ and $m_t=0$ exactly when $f_t=0$. |
| Lemma 4 | [`Grid.lemma4`](Grid/Results.lean#L40) | For a legal plan and $t\le N$, all four clipping bounds and both lower bounds on detached runs stated below. |
| Lemma 5 | [`Grid.late`](Grid/Transition.lean#L143) | For legal play and $d\le T\le N$ satisfying both transition tests at $T$, $4\sum_{t=T+1}^N e_t\le8w+(w-L)_+^2+H^2$. At $T=N$ the sum is empty. |
| Lemma 6 | [`Grid.rank`](Grid/Transition.lean#L171) | For every legal plan and natural $T$, $\sum_{r<T}F_r\le C$, $H(H-1)\le2C$ and $H^2-2H\le4\sum_{r<T}(F_r-(T-r))_+$. No transition hypothesis is needed. |
| Lemma 7 | [`Grid.lemma7`](Grid/Results.lean#L61) | Under the arm and column conditions below, for each $j<J$ at least $y_j$ shadowed board sites of radius at most $N$ in signed local column $+x_j$ burn by $T$. Some may lie below the axis. Also $\sum_{j<J} y_j\le X$. |

### Layers and the transition

At Manhattan radius $t$, a site is **clear** if the fire on the full lattice reaches it at time $t$ under the same protection schedule. Otherwise it is **shadowed**. A run is a maximal consecutive block of shadows around the diamond. A rooted run meets an axis. A detached run lies between axes. At radius zero the origin is clear and all run counts vanish. In Lemma 3 a clear gap on every arc precludes one run from joining two axes.

$A_t$ and $f_t$ count sites in rooted and detached runs respectively, and $m_t$ counts detached runs. $K_t$ counts earlier radii with a detached run. $W_t$ sums the excess over one detached run on those radii. A parent is a neighbour one step closer to the origin. A protection is effective if the site has a clear parent and is protected by its own radius. $Q_t$ is $t$ minus the number of effective protections of radius at most $t$.

Write $z_+=\max(z,0)$. Subtract $b_t=t-2(t-d)_+$ from the number of shadowed board sites at radius $t$ to get $e_t$. Of the shadowed board sites through radius $N$, let $X$ count those that **ever** burn. An arm is the initial shadowed segment of a directed quadrant arc starting at an axis. It is visible if it meets the board. For its length $P_i(t)$ and axial side distance $D_i$, put

$$
Z_i(t)=A_t-P_i(t)+K_t+d-D_i,\qquad Z_t=\min_{i=1,\ldots,8} Z_i(t).
$$

For $t\le d$, Lemma 4 gives $e_t\le -Q_t-W_t$. For $d<t\le N$, put $\sigma=t-d$.

| Visible arms | Upper bound on $e_t$ | If $e_t>1$ |
| --- | --- | --- |
| At least two | $1-Q_t-W_t$ | Impossible |
| Exactly one | $\sigma-Z_t-Q_t-W_t$ | $m_t\ge1$ |
| None | $2\sigma-A_t-K_t-Q_t-W_t$ | $m_t\ge2$ |

The two tests in `Good` are $t-d\le Z_t$ and $2(t-d)\le A_t+K_t$. At a cutoff $T$, put $H=T-K_T-A_T$, $C=\sum_{t=1}^T(Q_t+W_t)$ and $F_r=(r-A_r-K_T)_+$ for $0\le r<T$. The value of $K_T$ stays fixed throughout the rank sum. When $T\le N$, there are $w=N-T$ layers left through radius $N$. The count $L$ includes all protections made through time $T$ except effective protections of radius at most $N$. In particular an early protection beyond $N$ counts towards $L$.

### Return paths and column indices

Each arm $i$ has local coordinates pointing right along its directed axis and up into its quadrant. The [signed column](Grid/Marks.lean#L87) `xSigned i v` is the first local coordinate of $v$ after the axis choice and reflections. A count in column $+x_j$ requires `xSigned i v = (x j : ℤ)`. It excludes the opposite column $-x_j$. The row coordinate may have either sign.

For a legal plan, let $q$ count the attached rows strictly below the axis at $T$, as in `qLen p i T`. In each such row mark the rightmost effective protection among sites with positive local column and radius at most $T$. [The marks argument](Grid/Marks.lean#L58) ensures these exist and occur by the radius at which the row joins the root. A free column satisfies $1\le x<D_i$ and contains neither a mark nor a protection counted by $L$. The conversion `toNat` in `blocked` sends nonpositive spent columns to zero, outside the candidate range.

Lemma 7 assumes a legal plan, $d\le T<N$, an arm with $Z_i(T)=T-d$ and a natural $J$ satisfying $J=N-T-L-1$ in the integers. Take any strictly increasing family of free columns $x_j$ for $0\le j<J$ with $x_j+(J-j)\le D_i$. Lean index $j$ corresponds to paper index $j+1$. Set $h_j=\min(j+1,J-1-j)$. Take $y_j$ to be the first natural $y<h_j$ with $P_i(x_j+y-1)<y+1$, or $h_j$ if all tests pass. A zero height gives $y_j=0$. The family can be empty when the hypotheses admit $J=0$.

The paper uses the rightmost $J$ free columns in this argument. [The proof of the upper bound](Grid/Return.lean#L89) makes that choice for the exact ranks needed to charge failed tests to distinct earlier radii. Lemma 7 itself makes no rightmost selection assumption.

## Supporting declarations

| Declaration | Exact role |
| --- | --- |
| [`Grid.coordinate_change`](Grid/Coordinates.lean#L45) | For any source, centering sends it to zero, is injective, has image the whole board and preserves adjacency in both directions. |
| [`Grid.earliest`](Grid/Results.lean#L14) | For any plan, a board vertex is clear exactly when it burns on the board at its radius. |
| [`Grid.wall_lower`](Grid/Wall.lean#L96) | On every centered board the optimum is at least $B$. The proof constructs a legal wall, protecting the row-$y$ site at $x=1+\min(\lvert y\rvert,b)$ when present. |
| [`Grid.upper`](Grid/Pointwise.lean#L125) | Every legal plan saves at most $B+5N$ sites. |
| [`Grid.pointwise_board`](Grid/Pointwise.lean#L141) | Both bounds hold for the optimum on every centered board, including a board with one vertex. |
| [`Grid.attained`](Grid/Game.lean#L96) | Some legal plan realizes the maximum on each board. |
| [`Grid.transition`](Grid/Transition.lean#L70) | For each legal plan some $d\le T\le N$ passes both tests at every radius through $T$. If $T<N$, at least one test fails at $T+1$. |
| [`Grid.select_columns`](Grid/Columns.lean#L91) | Given legal play, $Z_i(T)=T-d$ and $J=N-T-L-1$ in the integers with $J$ natural, there exist strictly increasing free columns $x_j$ for $j<J$. Each has exactly $J-1-j$ free successors and satisfies $x_j+(J-j)\le D_i$. |
| [`Grid.target`](Grid/Return.lean#L129) | For legal play, $d\le T<N$, both tests at $T$ and failure at $T+1$ imply $(w-L)_+^2+H^2\le4(X+C)+8N$. |
| [`Grid.burn`](Grid/Burn.lean#L121) | For a legal plan, $T\le N$ and any arm with $q+1\le a$, take any $J$ distinct free columns $+x_j$ with natural heights $y_j$ satisfying the next row's height, time and arm tests for every $j<J$. Then $\sum_{j<J}y_j\le X$. No ordering or formula for $J$ is required. |
| [`Grid.burn_column`](Grid/Burn.lean#L43) | For legal play, $T\le N$, a free column $x$, $q+1\le a$, $y\le a$, $x+q+1+y\le T$ and $z<P_i(x+z-1)$ for every natural $z<y$, at least $y$ shadowed board sites of radius at most $N$ in signed local column $+x$ burn by $T$. |
| [`Grid.base_average`](Grid/Average.lean#L117) | For $n\ge2$, writing $s=\sum_o B(o)$, finite counting gives $5n^4-16n^3\le8s\le5n^4$. |

## Witnesses used in definitions

| Declaration | Exact role |
| --- | --- |
| [`Grid.idle`](Grid/Game.lean#L83) | On every board the plan with all stamps zero is legal. |
| [`Grid.outcome_mem`](Grid/Game.lean#L89) | For every legal plan its number of saved sites belongs to `outcomes`. Applied to `idle`, this supplies the nonempty set needed by `optimum`. |
| [`Grid.sourceBoard_ok`](Grid/Game.lean#L105) | For any source, sorting the two folded distances as $a,b$ gives $a\le b\le N-b\le N-a$ and $a+(N-a)=b+(N-b)$. There is no source for $n=0$. |
| [`Grid.firstGap_exists`](Grid/Run.lean#L17) | For any predicate $s$ on the natural numbers and any natural $t$, some $j$ satisfies $t<j$ or $s(j)$ fails. The witness $t+1$ always works. `firstGap` uses `Nat.find` to take the least such index. |

## From layer counts to the limit

The [pointwise argument](Grid/Pointwise.lean#L83) uses the early layers alone if $T=N$. Otherwise it combines the early bound $T-C$ with `late` and `target` to cancel the quadratic terms. In both cases $\sum_{t=1}^N e_t-X\le4N$. An upper bound on sites beyond $N$ in the two far corners suffices where the paper gives an exact count. Adding these sites and the comparison counts gives at most $B+b-a+4N\le B+5N$ survivors.

The [averaging argument](Grid/Average.lean) counts level sets of the folded coordinates and their maximum for both parities of $n$. This replaces the continuous coupling and integral in §7. [The rate proof](Grid/Rate.lean) sums the per-source bounds, divides by $n^4$ and squeezes the mean between $5/8-7/n$ and $5/8+7/n$ for all $n\ge2$.

## Scope and verification

The proofs cover every finite square size $n\ge2$, with no upper cutoff and no unproved tail. The finite error bounds are $5(n-1)$ sites and $7/n$ in the uniform mean fraction. Their sharpness and the existence of a limit for $n(\rho(n)-5/8)$ remain undetermined here. Convergence does not imply eventual equality.

The separate corner and center observations, the illustrative play in §3.2, and the discussion of hexagonal and triangular grids are outside the formal claims. The exhaustive small-grid searches in the preprint's `verify.py` compute exact optima for $2\le n\le5$ and enumerate legal prefixes of length $n-1$ up to source symmetry for $2\le n\le4$. These computations and the other simulation tests are outside Lean. No search output is an input to a proof.

- [`GridChallenge.lean`](GridChallenge.lean) imports only Mathlib modules. It has 24 `by sorry` placeholders, one per comparison target including each of the four witnesses. Every definition has a body. The proofs are in the separate Solution import tree.
- [`GridSolution.lean`](GridSolution.lean) publicly imports `Grid`, which exports the proved results. The [Lake configuration](lakefile.toml) builds `Grid` and `GridSolution` by default with warnings treated as errors. The Challenge is a separate target. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
- The toolchain is Lean 4.35.0. The [manifest](lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

### Provenance and review

The [v1.0.1 companion](https://zenodo.org/records/25696858/files/firefighter-5-8-lean4-v101.tar.gz) supplies the proof library. Its 20 export roots are the first 20 targets here. The comparison also selects two existing proofs (`idle` and `outcome_mem`) and two proofs factored out of definitions (`sourceBoard_ok` in `Grid/Game.lean` and `firstGap_exists` in `Grid/Run.lean`). Those are the only two library files that differ from the companion. This project adds the Challenge and Solution modules and their comparison configuration.

On **2026-12-28** the reported Colab High-RAM Linux run passed the build with warnings treated as errors, the separate `GridChallenge` build and the six-kernel Comparator check (`--paranoid`, exit 0). The Solution had zero `sorry` placeholders and used only the permitted axioms listed above. The run used `--inadvisably-no-sandbox`. This was a project check. No Palomar submission, approval or registration is claimed.

## Authorship and license

Peiwei Wu and Qian Peng directed the research, developed the mathematical framework and proof strategy, and reviewed and revised the manuscript and formalization scope. The companion credits Antigravity and Codex with proof exploration, Lean formalization, verification scripts and manuscript drafting. Codex also prepared this repository and compared the statements to the manuscript. No independent human peer review is claimed.

[Formalization metadata](formalization.yaml) records the sources, reuse and review. The repository is distributed under the [MIT License](LICENSE).
