# Deterministic Online Metric Matching on the Real Line with Competitive Ratio $(\log n)^{1/2+o(1)}$

Qian Peng and Peiwei Wu · December 29, 2026 · v2.0.2

[Preprint](main.pdf) · [TeX source](main.tex) · [Python verifier](verify.py) · [Verification scope](CHECKS.md) · [Citation](CITATION.cff) · [GitHub repository](https://github.com/zxcipo753/deterministic-sublogarithmic-online-metric-matching-line)

[Zenodo concept DOI 10.5281/zenodo.25753034](https://doi.org/10.5281/zenodo.25753034) · [Corresponding author Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Guarantee

For $n$ labeled servers at arbitrary known real coordinates, a deterministic algorithm assigns each request immediately and irrevocably to a free label. For every prefix of length $t\le n$ and an absolute constant $C$,

$$
\mathrm{ALG}_t \le C\sqrt{\log(2n)}\,\bigl(1+\log\log(4n)\bigr)\,\mathrm{OPT}_t .
$$

Here $\mathrm{OPT}_t$ is the minimum cost of an injection of the first $t$ requests into the original labels. The guarantee allows repeated coordinates, adaptive arrivals and adaptive stopping. It uses zero advice and has no additive term or dependence on coordinate spread.

The bound matches the exponent $1/2$ in the [Peserico–Scquizzato lower bound](https://doi.org/10.1145/3594873). Removing the remaining $1+\log\log(4n)$ factor to obtain $O(\sqrt{\log n})$ remains open. The algorithm uses exact real arithmetic and exponential-time enumeration of prefix fits. We make no polynomial-time claim. The [randomized result](https://doi.org/10.5281/zenodo.25758166) gives $\Theta(\sqrt{\log n})$ in expectation against an oblivious adversary.

## How the proof works

Sections 2–4 fit the number of unused servers to each request prefix and average the fits over prices. Gaps between free servers share a rounding threshold. A bit changes only after enough votes accumulate in its window.

Section 5 bounds matching cost in terms of recorded near-ties, called hits. In Sections 6–9, the first sufficiently long assignment covering a window lets us compare earlier hits in that window. The proof selects disjoint time intervals at each cut to control how far the fits can move. Section 10 transfers the grid bound to real coordinates by pairing unused real and virtual servers. Section 11 gives the lower-bound comparison.

## Reproduction

Check the distributed files before rebuilding. Use Python 3.9 or newer with assertions enabled and the standard library. Tectonic builds the paper from the single TeX file.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
SOURCE_DATE_EPOCH=1798502400 tectonic -Z deterministic-mode main.tex
~~~

The manifest covers `main.tex`, `main.pdf`, `verify.py`, `README.md` and `CITATION.cff`. The verification notes and deposit metadata are outside the manifest.

## Lean 4 verification

The companion archive `Match-lean4-e2e-v202.tar.gz` contains Lean 4 proofs of all seven numbered results. Both prefix bounds use the proved grid cost and hit estimates. The hit analysis compares each hit directly with the first observation of its window. The lower bound uses a different family of inputs. See “Formalization” in the paper for the scope of the proofs.

Extract the archive into an empty subdirectory of the repository checkout, keeping the hidden .zenodo.json file in the parent directory. From that subdirectory, check the files, theorem statements and recorded replay results with Python 3.

```sh
python3 -I -B verify_bundle.py ../main.tex
```

This check reads the recorded evidence. It does not run the Lean kernel. The independent finite checks in `verify.py` are described below.

## What the verifier checks

The exhaustive four-site block checks **385 distinct primal states** by direct enumeration. The full grid suite covers **981 distinct primal states**, including those 385. The script compares fits only on inputs with at most three labels.

| Grid replays | Runs | Long steps | Marks | Hits | Votes | Toggles | Observed windows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 1,837 | 15 | 871 | 10 | 0 | 0 | 0 |
| Prescribed states | 78 | 6 | 130 | 0 | 0 | 0 | 0 |

All these grids have $B=1$. A hit records a near-tie. The routing rule decides separately whether it casts a vote. Prescribing initial bits and setting the spatial factor to one changed 20 assignment paths. Neither group exercised a counter update or a later window observation.

Two **separate abstract tests** cover 9,780 six-update counter histories at thresholds 1–4 and 10,234 observation schedules. The first assumes a common direction for good votes. The second tests interval selection with supplied observation times. The proof establishes how votes, fitted counts and observations interact on an actual execution.

[Verification scope](CHECKS.md) gives the input sets, counting conventions and remaining finite checks. A successful run ends with `All finite checks passed.` The script does not certify the competitive ratio.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
