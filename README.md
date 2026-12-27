# The Asymptotic Surviving Rate of the Finite Square Grid is 5/8

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 28, 2026 · [Concept DOI](https://doi.org/10.5281/zenodo.25695187) · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/finite-square-grid-firefighter-surviving-rate)

## Result

One vertex ignites on the $n\times n$ square grid. Before each spread, one firefighter can permanently protect one unburnt vertex. For a known source $o$, let $S(o)$ be the maximum number of vertices that never burn, including protected vertices. If the distances in edges from $o$ to the sides are $a\le b\le c\le d$, then for $n\ge 2$,

$$
nd-b(c+1) \le S(o) \le nd-b(c+1)+5(n-1).
$$

Averaging the optimum over a uniform source gives $|\rho(P_n\square P_n)-5/8|\le 7/n$. This proves [Conjecture 2 of Gavenčiak, Kratochvíl and Prałat](https://arxiv.org/abs/1305.7076). The estimate does not determine the sharp error constant or cover hexagonal or triangular grids.

Section 3.2 gives an example in which counting every vertex missed by shortest paths overestimates the wall count by a quadratic term. Sections 4–6 bound this excess by tracking losses on successive layers and counting vertices that burn along longer paths.

## Reproducing the checks

Run the integrity check on the original files before rebuilding the PDF. The manifest covers the six public files (including the Lean 4 companion archive) other than the manifest itself. It omits the hidden Zenodo metadata file.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -IB -W error verify.py
```

The verifier uses the Python 3 standard library and requires assertions. All tests are self-contained and correspond directly to the argument, example, and equations (1)–(13) in the manuscript.

| Grid side | Exact optimal surviving rate | Legal prefixes of length $n-1$ over source representatives |
| --- | --- | ---: |
| 2 | $1/2$ | 4 |
| 3 | $46/81$ | 147 |
| 4 | $19/32$ | 4,617 |
| 5 | $378/625$ | Not enumerated |

The exact search optimizes over burning and protected sets. A separate simulation checks 6,438 plays, including the prefixes above extended by idling, wall schedules through $n=23$, the example for $2\le k\le12$, and constructed and seeded tests. It checks 356 plays in the return-path case. The count $L$ in Section 4.1 includes early protections beyond radius $N=n-1$, matching the script. The arithmetic tests check the comparison identity and the discrete average of the wall bound through $n=101$, and evaluate the limiting integral with rational arithmetic. The general proof is analytic.

To rebuild the paper with Tectonic, run the following command in this directory. The bibliography is embedded in the source. A fresh build may change the PDF checksum.

```sh
tectonic main.tex
```

## Lean 4 formalization (end-to-end)

Version `1.0.1` adds the end-to-end Lean 4 companion archive `firefighter-5-8-lean4-v101.tar.gz` (all seven numbered results formalized unconditionally across 20 audited root declarations without custom axioms, verified across four independent kernel gates; see `README.md` and `SCOPE.md` inside the archive).
