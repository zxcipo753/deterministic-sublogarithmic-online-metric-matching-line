# Deterministic $O((\log n)^{2/3})$-Competitive Online Metric Matching on the Real Line

Qian Peng and Peiwei Wu · December 29, 2026 · v1.0.1

[Zenodo concept DOI 10.5281/zenodo.25753034](https://doi.org/10.5281/zenodo.25753034) · [Contact Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint](main.pdf) · [TeX source](main.tex) · [Python verifier](verify.py) · [GitHub repository](https://github.com/zxcipo753/deterministic-sublogarithmic-online-metric-matching-line)

## Result

Given the locations of $n$ servers on the real line, the algorithm assigns each arriving request immediately and irrevocably to an unused server. For every prefix of length $q\le n$, its cost is at most

$$
C\lceil\log_2(2n)\rceil^{2/3}\,\mathrm{OPT}_q
$$

for an absolute constant $C$. Here $\mathrm{OPT}_q$ is the minimum cost of an injection from the prefix into the known servers. The guarantee holds against an adaptive adversary with zero advice, recourse or delay. It allows repeated coordinates, has no additive term and is independent of coordinate spread. It assumes exact real arithmetic and comparisons. The cost of locating a gap scale can depend on the input representation.

The algorithm cycles through $m$ ordered price pairs as gaps between free servers grow. Equation (17) bounds its ratio by $O(m^2+(1+\log n)/m)$. Taking $m=\lceil\lceil\log_2(2n)\rceil^{1/3}\rceil$ gives the stated exponent. Section 7 gives an explicit family with logarithmic ratio for the fixed pair $(1/4,1/2)$.

The deterministic order remains open between the [lower bound of Peserico and Scquizzato](https://doi.org/10.1145/3594873) and this upper bound. The [companion paper](https://doi.org/10.5281/zenodo.25753409) establishes $\Theta(\sqrt{\log n})$ for randomized matching against an oblivious adversary. The deterministic proof is self-contained.

## Lean 4 proofs

The separate supplement `Match-lean4-e2e-v101.tar.gz` contains the proofs of all five numbered results. Theorem 1 covers the exact-real rule, including injectivity and agreement of its decisions on common prefixes. The three lemmas bound variation, runs and marked lengths. Proposition 1 gives the two exact costs at every positive tree height. The scope excludes verification of executable code and bit complexity.

Place the supplement next to `main.tex`. The archive stores files at its root, so extract it into a new directory. With Python 3 and XZ Utils, inspect the recorded replays and the compressed proof export as follows.

~~~sh
mkdir match-lean4
tar -xzf Match-lean4-e2e-v101.tar.gz -C match-lean4
(cd match-lean4 && python3 -B verify_bundle.py ../main.tex && python3 -B dependencies.py)
~~~

The supplement's README describes how to reproduce the kernel checks. Its original source references point to v1.0.0. The five numbered statements are unchanged in v1.0.1.

## Reproduction

The verifier uses Python 3.8 or later and the standard library. Run it with assertions enabled. From the directory containing the files, use

~~~
python3 -B verify.py
python3 -B verify.py --grid-n 5 --random 1000 --seed 940628
~~~

| Check | Default | Extended |
| --- | ---: | ---: |
| Grid instances | 10,416 | 67,760 |
| Total instances | 10,641 | 68,785 |
| Assignments | 42,386 | 336,091 |
| Profile families enumerated in full | 4,312 | 4,831 |
| Minimum slacks checked in (11) | 171,329 | 1,349,719 |

The suites overlap. The grid tests cover every server multiset and every ordered request list of equal size on the coordinates 0, 1, 2 and 3 through $n=4$ or $n=5$, respectively. Other tests exercise exact scale boundaries, coincident locations, repeated crossings, nonuniform spacing, alternative choices of $m$ and the first three-pair size $n=129$. The fixed-pair tests check each prescribed decision and both costs for $n=2,4,8,16,32,64$.

The online implementation sees one request at a time. A separate audit uses the completed input to recompute the price tests via minimizing suffixes, check the potential inequality over all feasible profiles by dynamic programming, and verify the cost and run bounds on each trace. Coordinates are integers in units of a common rational step. The general real-input theorem and the prefix extension are proved in the paper.

Check the distributed files before rebuilding with Tectonic. `SHA256SUMS.txt` covers the paper, source, Python verifier, README and citation file. The deposit metadata in `.zenodo.json` is outside this manifest. The Lean supplement has its own checksum manifest.

~~~
shasum -a 256 -c SHA256SUMS.txt
SOURCE_DATE_EPOCH=1798502400 tectonic main.tex
~~~
