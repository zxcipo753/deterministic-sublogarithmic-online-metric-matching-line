# Deterministic Online Metric Matching on the Real Line with Competitive Ratio $(\log n)^{1/2+o(1)}$

Qian Peng and Peiwei Wu · December 29, 2026 · v2.0.0

[Preprint](main.pdf) · [TeX source](main.tex) · [Python verifier](verify.py) · [Citation](CITATION.cff) · [GitHub repository](https://github.com/zxcipo753/deterministic-sublogarithmic-online-metric-matching-line)

[Zenodo concept DOI 10.5281/zenodo.25753034](https://doi.org/10.5281/zenodo.25753034) · [Corresponding author Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Guarantee

For $n$ labeled servers at arbitrary known real coordinates, a deterministic algorithm assigns each request immediately and irrevocably to a free label. For every prefix of length $t\le n$ and an absolute constant $C$,

$$
\mathrm{ALG}_t \le C\sqrt{\log(2n)}\,\bigl(1+\log\log(4n)\bigr)\,\mathrm{OPT}_t .
$$

Here $\mathrm{OPT}_t$ is the minimum cost of an injection of the first $t$ requests into the original labels. The guarantee allows repeated coordinates, adaptive arrivals and adaptive stopping. It uses zero advice and has no additive term or dependence on coordinate spread.

The bound matches the exponent $1/2$ in the [Peserico–Scquizzato lower bound](https://doi.org/10.1145/3594873). Removing the remaining $1+\log\log(4n)$ factor to obtain $O(\sqrt{\log n})$ remains open. The algorithm uses exact real arithmetic and exponential-time enumeration of prefix fits. We make no polynomial-time claim. The [randomized result](https://doi.org/10.5281/zenodo.25750843) gives $\Theta(\sqrt{\log n})$ in expectation against an oblivious adversary.

## What changed

The [earlier manuscript](https://doi.org/10.5281/zenodo.25755989) was titled *Deterministic O((log n)^(2/3))-Competitive Online Metric Matching on the Real Line*. The new algorithm averages prefix fits over prices and lets gaps between free servers share a rounding threshold. A bit controlling that threshold changes only after enough near-ties have been recorded in its window.

Sections 2–4 define the fits and the online rule. Section 5 charges matching cost to recorded near-ties. Sections 6–9 use a later assignment covering each observed window to compare earlier votes and bound their number on one execution. Section 10 transfers the result to real coordinates by pairing the unused real and virtual servers. Section 11 gives the lower-bound comparison.

The separate Lean 4 archive for v1.0.1 covers only the earlier $O((\log n)^{2/3})$ bound.

## Reproduction

Check the distributed files before rebuilding. Use Python 3.9 or newer with assertions enabled and the standard library. Tectonic builds the paper from the single TeX file.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
SOURCE_DATE_EPOCH=1798502400 tectonic main.tex
~~~

The manifest covers main.tex, main.pdf, verify.py, README.md and CITATION.cff. The deposit metadata in .zenodo.json is outside the manifest.

## What the verifier checks

The program runs all suites without arguments. A successful run ends with **All finite checks passed.** The four final groups of tests concern the new argument.

| Test | Finite scope |
| --- | --- |
| Rounding | 1,837 grid inputs, 385 distinct prefix states compared with direct enumeration, 15 long steps, 871 marks and 10 hits |
| Prescribed states | 78 extra runs with prescribed bits and spatial factor one, changing 20 assignment paths |
| Oscillation and counters | 6,561 threshold paths, 37,008 mesh charges, 9,780 six-update histories with thresholds 1–4 and 44 width and scale checks |
| Observations | 10,234 abstract time schedules, including 4,638 split epochs and 37,158 skipped hits, plus 29,900 ordered nested gap pairs |
| Real-coordinate conversion | 648 three-label rational inputs, 1,451 phase starts and 188 changes of partner using a virtual nearest-site rule |

The small physical grids cannot fill the theoretical counters of threshold $W=P^2R$. The prescribed states test local decisions. The counter histories test the batch inequality assuming a common good direction. The schedule tests isolate the selection of disjoint intervals. The proof in Sections 6–9 establishes the common direction and the full counter and charging bounds analytically. The real-coordinate tests isolate the conversion from the grid guarantee. The script also retains earlier tests of restricted interval constructions. Passing these checks does not certify the competitive ratio.
