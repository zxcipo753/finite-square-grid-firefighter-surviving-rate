# The Exact Surviving Rate of Finite Square Grids

Peiwei Wu and Qian Peng  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 28, 2026; expanded December 30, 2026

[Manuscript](main.pdf) · [Manuscript source](main.tex) · [Finite checks](verify.py) · [Repository](https://github.com/zxcipo753/finite-square-grid-firefighter-surviving-rate) · [Concept DOI](https://doi.org/10.5281/zenodo.25695187)

The [archived preprint and Lean companion](https://doi.org/10.5281/zenodo.25696858) appeared under the title *The Asymptotic Surviving Rate of the Finite Square Grid is 5/8*. The exact formulas below are proved in the present manuscript. The linked deposit covers the earlier asymptotic result.

## Results

A fire starts at a known vertex of the Cartesian product of two paths. Before each spread, one firefighter may permanently protect one unburnt vertex. For a source $o$ at ordered side distances $a\le b\le c\le d$ on an $n\times n$ grid, $n\ge2$, the maximum number saved is

$$S(o)=nd-bc.$$

Thus the wall in [Wang and Moeller, Algorithm 2.1](https://combinatorialpress.com/jcmcc-articles/volume-041/fire-control-on-graphs/) is optimal for every source, answering [Finbow and MacGillivray, Problem 14](https://ajc.maths.uq.edu.au/pdf/43/ajc_v43_p057.pdf#page=18). For a uniformly random source the optimal expected fraction saved is

$$\rho(P_n\square P_n)=\frac58-\frac{1}{2n^2}-\frac{\mathbf{1}_{\{n\ \mathrm{odd}\}}}{8n^4}.$$

The limiting surviving rate is $5/8$. At a central vertex of either a $2k\times 2k$ or a $(2k+1)\times(2k+1)$ grid, exactly $k(k+1)$ vertices can be saved. These results settle [Conjectures 2 and 8 of Gavenčiak, Kratochvíl and Prałat](https://doi.org/10.1016/j.disc.2014.06.020).

Sections 3–6 explain why a count based on shortest paths alone can be too large by a quadratic term. An interval missed by all shortest paths either loses sites as it propagates or permits later arrivals along columns. The proof counts the protections that could prevent those arrivals.

Section 8 gives exact pointwise and mean values for $n\times(n+r)$ grids, $n\ge2$ and $r=1,2$. It also characterizes when the specified wall across the shorter side followed by idling is optimal on a nonsquare rectangle. The rectangular notation pairs opposite sides by direction. When the two farthest sides are tied, orient the longer dimension horizontally for the pointwise formula.

## Scope of the Lean 4 archive

[The original companion](firefighter-5-8-lean4-v101.tar.gz) is preserved byte for byte. The source digest in its `verification.json` and the numbered results in its `SCOPE.md` refer to the archived manuscript. For $B=nd-b(c+1)$ it proves

$$ B\le S(o)\le B+5(n-1),\qquad |\rho(P_n\square P_n)-5/8|\le 7/n,\qquad \lim_{n\to\infty}\rho(P_n\square P_n)=5/8.$$

The development covers the legal game, maximization, estimates on whole diamonds and a return argument with linear slack. The exact count, exact averages, strengthened deficit and return estimates, and rectangle results are proved analytically in `main.tex`. The archive contains its own instructions, statements, dependencies and replay records.

## Reproduction

The bibliography is embedded in `main.tex`. Check the distributed files before rebuilding. The Python program uses only the standard library and requires assertions.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B -W error verify.py
tectonic main.tex
```

The independent game search uses burning and protected sets. It optimizes every source up to symmetry on the following boards, with the longer side listed first.

| Square | Optimal mean | Legal prefixes through round $n-1$ up to source symmetry |
| --- | --- | ---: |
| $2\times2$ | $1/2$ | 4 |
| $3\times3$ | $46/81$ | 147 |
| $4\times4$ | $19/32$ | 4,617 |
| $5\times5$ | $378/625$ | Not enumerated |

The rectangular searches cover $3\times2$, $4\times3$, $5\times4$, $4\times2$, $5\times3$, $6\times4$, $5\times2$, $6\times3$, $7\times2$ and $7\times3$. The square simulations check 6,438 plays, including the above prefixes extended by idling, walls through $n=23$, the example from Section 3.2 and selected longer plays. The arithmetic tests sum the predicted pointwise values for all three shapes through $n=101$. None of these finite tests is a premise of the proofs.
