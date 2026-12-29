# Verification scope

Run `python3 -B verify.py` with Python 3.9 or newer, the standard library and assertions enabled. A successful run ends with `All finite checks passed.` The [paper](main.pdf) proves the competitive ratio analytically. The [script](verify.py) checks finite instances and individual inequalities. It does not mechanically certify the theorem.

## Grid replays

| Group | Runs | Long steps | Marks | Hits | Votes | Toggles | Observed windows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 1,837 | 15 | 871 | 10 | 0 | 0 | 0 |
| Prescribed states | 78 | 6 | 130 | 0 | 0 | 0 | 0 |

The ordinary runs start with every bit off and use the spatial factor in Section 4. They comprise four blocks.

- **1,456 exhaustive inputs.** For one, two and three labels on sites 0 through 3, the script pairs every sorted server multiset with every ordered request string of the same length.
- **80 seeded inputs.** The generator uses seed 30806, four to eight labels and grid endpoints chosen from 5, 7, 12 and 18.
- **300 two-label inputs.** For each gap $g$ from 2 through 25, the servers are at $0$ and $g$. Each interior integer $r$ gives the request pair $(r,r)$.
- **One four-label input.** The servers are at $(0,0,8,8)$ and the requests are $(4,5,4,7)$.

The 78 additional runs use three initial bit masks on each of 26 inputs and set the spatial factor to one. They retain the original counter thresholds. All grids have $B=1$, so masks 1 and 3 give the same initial bit and mask 2 leaves it off. The count measures runs, including repeated settings. In 20 runs the sequence of chosen sites differed from the ordinary run on the same input. These tests make no reachability claim for prescribed states.

### Which fits are compared

For inputs with at most three labels, `check_grid_primal` enumerates every nondecreasing unused profile with values in $[0,m]$. It compares the greatest minimizing profile with the binary-level calculation at each proposed interior breakpoint and at one midpoint between consecutive breaks, including 0 and 1 as interval boundaries. It checks feasibility at ties. It does not independently enumerate all pairwise intersections of the affine costs.

The cache key consists of the full imbalance vector $F$, the remaining label count $m$ and the initial label count $n$. The four-site block accounts for **385 distinct primal states**. The two-label block adds 596, giving **981 distinct primal states across the full grid suite**. These are counts of states. A state can involve several price comparisons.

### What happens after a mark

Marks count edge occurrences with multiplicity. A hit records the first qualifying near-tie at an edge and scale. A vote is counted only when the routing rule sends an increment to a counter. A toggle counts a change of its bit after all votes for an assignment have been collected. The program counts each observed window once per mode and epoch in each run, using the first assignment segment that contains the whole window and has length at least $PW$.

On the ordinary grids every edge lies in the tapered part of its window. The 10 hits cast **zero votes**. The prescribed runs recorded no hits. Neither group reached a counter update through a vote. Since $W=P^2R$ and $R\ge 1$, every observation requires a segment of length at least $P^3$, longer than any segment here. The zero observation counts follow from this length test.

The replays also check marker variation, spatial ordering, crossing directions, marking inequalities and sorted matching cost. Sections 6–9 prove the joint bounds on window observations, votes and matching cost.

## Separate abstract tests

- **9,780 counter histories.** For each threshold $W$ from 1 through 4, the script tests every six-update sequence with increments in $\{1,\ldots,W\}$ and both choices of a common good direction. It checks the toggle and good-vote bounds after each update. The common direction is an assumption of this test and is proved in Section 8.
- **10,234 observation schedules.** Seven hits occupy up to four epochs. Each epoch receives an allowed observation time or no observation. The selection procedure skips 37,158 hits and splits epochs 4,638 times across the schedules. It tests disjoint interval selection with supplied times. It does not generate the fitted profiles or observations of a grid execution.

Neither total is included in the grid replay table.

## Other finite checks

- **Oscillation and scales.** The script checks 6,561 four-time paths for a single threshold in eighths, 37,008 mesh charges, 44 width and scale combinations, and the constant arithmetic in Section 9.
- **Geometry.** The script tests 29,900 ordered pairs of nested gaps of length at most 23 around one edge, including 1,136 forced long crossings.
- **Real coordinates.** On 648 rational three-label inputs, a virtual nearest-site rule exercises grouping, replay and pool pairing, with 1,451 phase starts and 188 changes of partner. This isolates the conversion in Section 10. The grid competitiveness estimate and the lower-bound argument in Section 11 are analytic.

The separately labeled auxiliary examples at the start of the program contribute to none of these totals. The proof does not use them.
