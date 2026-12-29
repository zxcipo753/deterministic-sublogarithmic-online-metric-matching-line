#!/usr/bin/env python3
"""Deterministic online metric matching on the real line. Python 3.8+.

Run 'python3 verify.py' for the default checks. No packages or web access.
Coordinates are integers in units of 1/unit, so rational tests are exact.
Online.serve takes one request. Only the separate auditor sees the suffix.
"""

import argparse
import random
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, product
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run without -O so all checks are enabled")

BASE = Fraction(9, 8)


@lru_cache(maxsize=8192)
def scale(width, unit=1):
    """Exact floor of log base 9/8 of width/unit, including negative scales."""
    assert width > 0 and unit > 0
    d = Fraction(width, unit)
    lo, hi = -1, 1
    while BASE ** lo > d:
        lo *= 2
    while BASE ** hi <= d:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if BASE ** mid <= d:
            lo = mid
        else:
            hi = mid
    return lo


def parameters(n):
    m = 1
    while m ** 3 < (2 * n - 1).bit_length():
        m += 1
    return m


def prices(m):
    # Denominator 8m. Indices in the program start at 0.
    return [(2*m + 4*i, 2*m + 4*i + 2) for i in range(m)]


def penalty(q, p, den):
    return p*q if q >= 0 else (p-den)*q


def prefix_optimum(f, weights, remaining, p, den):
    """DP over the known atoms, returning the least minimizing Y.

    A state stores (scaled total cost, lexicographically least sequence)
    for the given last value. Prefix minima allow all previous values <= y.
    """
    row = [(0, ())] * (remaining + 1)
    for b, w in zip(f, weights):
        best = row[0]
        nxt = []
        for y, entry in enumerate(row):
            best = min(best, entry)
            nxt.append((best[0] + w*penalty(b-y, p, den), best[1] + (y,)))
        row = nxt
    return min(row)[1]


class Step(NamedTuple):
    server_id: int
    gap: int = 0           # zero for coincident or exterior
    s: int = 0
    left_test: bool = False
    right_test: bool = False


class Online:
    """Prefix-only implementation. IDs are indices into the supplied servers."""

    def __init__(self, servers, unit=1, bands=None):
        self.servers = tuple(servers)
        self.n = len(self.servers)
        self.free = set(range(self.n))
        self.arrived = []
        self.unit = unit
        self.m = parameters(self.n) if bands is None else bands
        assert self.n and self.m > 0 and self.unit > 0

    def serve(self, r):
        assert self.free
        self.arrived.append(r)
        coords = sorted(self.servers[i] for i in self.free)
        u = bisect_right(coords, r)
        step = ()
        if u == 0 or u == len(coords) or coords[u-1] == r:
            target = min(coords, key=lambda x: (abs(x-r), x))
        else:
            a, b = coords[u-1], coords[u]
            s = scale(b-a, self.unit)
            low, high = prices(self.m)[s % self.m]
            grid = sorted(set(self.servers).union(self.arrived))
            i = grid.index(r)
            weights = [v-x for x, v in zip(grid, grid[1:])]
            balance = Counter(self.servers)
            balance.subtract(self.arrived)
            f, current = [], 0
            for x in grid[:-1]:
                current += balance[x]
                f.append(current)
            args = (f, weights, len(coords)-1)
            left = prefix_optimum(*args, high, 8*self.m)[i-1] < u
            right = prefix_optimum(*args, low, 8*self.m)[i] >= u
            take_left = left if left != right else (r-a <= b-r)
            target = a if take_left else b
            step = (b-a, s, left, right)
        idx = min(i for i in self.free if self.servers[i] == target)
        self.free.remove(idx)
        return Step(idx, *step)


# Independent optimizer on the final grid. Each positive level of Y occupies
# a suffix. Its cost increment per atom is -p when F >= level, else den-p.
# Use the shortest minimizing suffix. As the level rises all increments are
# nondecreasing, so these shortest suffixes nest and give the least optimal Y.
def level_optimum(f, weights, remaining, p, den):
    starts = [0] * (len(f) + 1)
    last = 0
    for level in range(1, remaining+1):
        start, best, value = len(f), 0, 0
        for i in range(len(f)-1, -1, -1):
            value += weights[i] * ((den if f[i] < level else 0) - p)
            if value < best:
                start, best = i, value
        assert start >= last
        starts[start] += 1
        last = start
    y = 0
    q = []
    for i, b in enumerate(f):
        y += starts[i]
        q.append(b-y)
    return tuple(q)


def check_invariant(f, weights, remaining, low, high, den, marker, drops):
    """Minimize lhs minus rhs of (11) over *all* feasible profiles by DP."""
    row = [0] * (remaining + 1)
    delta = high-low
    for i, b in enumerate(f):
        best = row[0]
        for y in range(remaining+1):
            best = min(best, row[y])
            q = b-y
            row[y] = best + weights[i] * (
                penalty(q, low, den) - delta*max(marker[i]-q, 0))
    assert min(row) >= delta*drops, (f, marker, min(row), drops)


def brute_optima(f, weights, remaining, den, expected):
    """Enumerate the whole lattice and check all greatest minimizers."""
    best, maximal = {}, {}
    for ys in combinations_with_replacement(range(remaining+1), len(f)):
        q = tuple(b-y for b, y in zip(f, ys))
        pos = sum(w*max(b, 0) for b, w in zip(q, weights))
        neg = sum(w*max(-b, 0) for b, w in zip(q, weights))
        for p in expected:
            score = p*pos + (den-p)*neg
            if p not in best or score < best[p]:
                best[p], maximal[p] = score, q
            elif score == best[p]:
                maximal[p] = tuple(map(max, maximal[p], q))
    assert maximal == expected


class Flip(NamedTuple):
    kind: str
    gap: int
    s: int
    h: int                 # number of leading reference ones
    value: int
    long: bool
    marked: int            # four times the length marked in this atom


def weighted_distance(a, b, weights):
    return sum(abs(u-v)*w for u, v, w in zip(a, b, weights))


def inspect_cell(events, width, m, K, changes):
    """Run counts and the two quarter bounds, with no rounding of marks."""
    mid = [z for z in events if z.kind == 'mid']
    order = {'small': 0, 'mid': 1, 'large': 2}
    assert sum(z.kind == 'large' for z in events) <= 1
    for x, y in zip(events, events[1:]):
        assert x.value != y.value and order[x.kind] <= order[y.kind]
        if y.gap:
            assert x.gap and x.gap <= y.gap
    runs = 0
    for (s, h), group in groupby(mid, key=lambda v: (v.s, v.h)):
        runs += 1
        group = list(group)
        j = s % m + 1
        for v in group:
            assert j >= h or v.value == 1
            assert j <= h+1 or v.value == 0
            assert not v.long or v.value == (j <= h)
        # All flips in the group affect the entire atom. Thus a marked
        # portion of any one flip forces every opposite flip to be long.
        marked = [z for z in group if z.marked]
        if marked:
            assert all(z.value == marked[0].value for z in marked)
            assert all(z.long for z in group if z.value != marked[0].value)
        assert sum(z.marked for z in group if z.long) <= 4*width
        assert sum(z.marked for z in group) <= 4*width*(1+sum(z.long for z in group))
    assert m*runs <= 4*(K+2*m+m*changes)
    return runs


def audit(servers, requests, unit=1, bands=None, brute=False):
    """Run the algorithm, then audit the execution on a fully refined grid."""
    n = len(servers)
    assert n == len(requests) and n >= 1
    online = Online(servers, unit, bands)
    steps = [online.serve(r) for r in requests]
    assert sorted(z.server_id for z in steps) == list(range(n))
    costs = [abs(servers[z.server_id]-r) for z, r in zip(steps, requests)]
    A = sum(costs)
    W = sum(abs(a-b) for a, b in zip(sorted(servers), sorted(requests)))
    assert W <= A and (W or not A)

    m = online.m
    den = 8*m
    pairs = prices(m) + [(m, 2*m), (6*m, 7*m)]
    grid = sorted(set(servers).union(requests))
    atoms = grid[:-1]
    weights = [r-l for l, r in zip(atoms, grid[1:])]
    zero = (0,)*len(atoms)
    markers = {pair: zero for pair in pairs}
    drops, variation = Counter(), Counter()
    changes = Counter()
    events = defaultdict(list)
    prev = zero
    free = set(range(n))
    small = middle = large = long_cost = quarter = 0
    K = 2 + scale(4*n) + int(BASE ** scale(4*n) != 4*n)
    stats = Counter(instances=1, steps=n, zero_opt=int(W == 0))

    for t, (z, cost, r) in enumerate(zip(steps, costs, requests), 1):
        b = servers[z.server_id]
        coords = [servers[i] for i in free]
        assert z.server_id in free and b in coords
        free.remove(z.server_id)
        remaining = n-t
        f = tuple(sum(x <= a for x in servers) - sum(x <= a for x in requests[:t])
                  for a in atoms)
        actual = tuple(v - sum(servers[i] <= a for i in free)
                       for a, v in zip(atoms, f))
        assert weighted_distance(prev, actual, weights) == cost
        opt = {p: level_optimum(f, weights, remaining, p, den)
               for p in sorted(set(sum(pairs, ())))}
        for x, y in zip(list(opt.values()), list(opt.values())[1:]):
            assert all(a >= b_ for a, b_ in zip(x, y))
        if brute:
            brute_optima(f, weights, remaining, den, opt)
            stats['lattices_enumerated'] += 1
        changed_now = set()
        for pair in pairs:
            low, high = pair
            before = markers[pair]
            now = tuple(max(h, min(a, l)) for a, l, h in zip(before, opt[low], opt[high]))
            drops[pair] += sum(w*max(a-b_, 0) for w, a, b_ in zip(weights, before, now))
            variation[pair] += weighted_distance(before, now, weights)
            markers[pair] = now
            check_invariant(f, weights, remaining, low, high, den, now, drops[pair])
            stats['invariant_minima'] += 1
            if pair in pairs[:m]:
                for i, (a, c) in enumerate(zip(before, now)):
                    for k in range(min(a, c)+1, max(a, c)+1):
                        changed_now.add((i, k))
        changes.update(changed_now)
        if r in coords:
            assert b == r and not cost and prev == actual
            stats['coincident'] += 1
            prev = actual
            continue

        inside = min(coords) < r < max(coords)
        is_long = False
        if inside:
            a = max(x for x in coords if x < r)
            c = min(x for x in coords if x > r)
            assert b in (a, c) and z.gap == c-a
            assert BASE ** z.s * unit <= z.gap < BASE ** (z.s+1) * unit
            low, high = pairs[z.s % m]
            # Equivalent tests on *all* crossed atoms, using the final grid.
            left = all(opt[high][i] >= prev[i]+1
                       for i, x in enumerate(atoms) if a <= x < r)
            right = all(opt[low][i] < prev[i]
                        for i, x in enumerate(atoms) if r <= x < c)
            assert (left, right) == (z.left_test, z.right_test)
            assert (b == a) == (left if left != right else r-a <= c-r)
            flag = 'both' if left and right else 'neither' if not (left or right) else 'one'
            stats['test_'+flag] += 1
            is_long = 2*cost > z.gap
            stats['long'] += int(is_long)
            if z.gap*2*n <= A:
                small += cost
                kind = 'small'
            elif z.gap <= 2*A:
                middle += cost
                long_cost += cost*is_long
                kind = 'mid'
            else:
                large += cost
                kind = 'large'
        else:
            assert z.gap == 0 and cost == min(abs(r-x) for x in coords)
            large += cost
            kind = 'large'
            stats['exterior'] += 1

        for i, (x, w) in enumerate(zip(atoms, weights)):
            if actual[i] == prev[i]:
                continue
            k = max(actual[i], prev[i])
            bit = int(b < r)
            assert actual[i]-prev[i] == 2*bit-1
            if (i, k) not in events:
                # First flip must have a witness from (13).
                assert bit == (k > 0)
                guard = pairs[-2] if bit else pairs[-1]
                assert int(markers[guard][i] >= k) == bit
            v = [int(k <= markers[p][i]) for p in pairs[:m]]
            assert v == sorted(v, reverse=True)
            if inside:
                assert k == f[i]-sum(q <= r for q in coords)+1
                if bit:
                    assert opt[low][i] >= k
                    assert not is_long or opt[high][i] >= k
                else:
                    assert opt[high][i] < k
                    assert not is_long or opt[low][i] < k
                assert not is_long or bit == v[z.s % m]
            else:
                assert all(int(k <= q[i]) == bit for q in opt.values())
            # Nearest quarter to the matched server, in units of 1/(4*unit).
            start, end = sorted((4*b, 3*b+r))
            mark = max(0, min(end, 4*(x+w))-max(start, 4*x))
            if kind == 'mid':
                quarter += mark
            events[i, k].append(Flip(kind, z.gap, z.s, sum(v), bit, is_long, mark))
        prev = actual

    assert prev == f and weighted_distance(prev, zero, weights) == W
    for pair in pairs:
        delta = pair[1]-pair[0]
        assert markers[pair] == f
        assert variation[pair]*delta <= (2*den+delta)*W
    touched = sum(weights[i] for i, k in events)
    tv = sum(variation[p] for p in pairs[:m])
    vector_changes = sum(weights[i]*c for (i, k), c in changes.items())
    assert touched <= variation[pairs[-1]]+variation[pairs[-2]] <= 34*W
    assert vector_changes <= tv <= (8*m*m+m)*W
    N = 0
    for (i, k), values in events.items():
        count = inspect_cell(values, weights[i], m, K, changes[i, k])
        N += weights[i]*count
        stats['repeated_in_run'] += sum(z.kind == 'mid' for z in values)-count
    assert N*m <= 4*((K+2*m)*touched + vector_changes*m)
    assert quarter == middle
    assert long_cost <= 4*N and middle <= 4*(N+long_cost)
    assert small+middle+large == A and 2*small <= A and large <= touched
    assert A*m <= (68*m + 160*(34*(K+2*m)+(8*m*m+m)*m))*W
    return A, W, stats


def fixed_pair_example(height):
    """The fixed-pair example in Section 7 of the paper."""
    n = 2**height
    requests, targets = [], []

    def block(i, size, sign):
        if size > 1:
            block(i, size//2, 1)
            block(i+size//2, size//2, -1)
            requests.append(10*i + 5*(size-1) + sign)
            targets.append(i+size-1 if sign == 1 else i)

    block(0, n, 1)
    return list(range(0, 10*n, 10)), requests+[0], targets+[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid-n', type=int, default=4, help='max n on the 4-point grid')
    parser.add_argument('--random', type=int, default=200, help='number of extra random tests')
    parser.add_argument('--seed', type=int, default=280694)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    report = Counter()

    def run(servers, requests, **kwargs):
        try:
            A, W, stats = audit(servers, requests, **kwargs)
        except Exception:
            print("Reproduce with audit(%r, %r, **%r)" % (servers, requests, kwargs))
            raise
        report.update(stats)
        return A, W

    # Comparisons on both sides of exact scale boundaries.
    for s in range(-50, 51):
        d = BASE**s
        w, u = d.numerator*100, d.denominator*100
        assert [scale(w+i, u) for i in (-1, 0, 1)] == [s-1, s, s]
    assert [parameters(i) for i in (1, 2, 128, 129)] == [1, 2, 2, 3]

    for n in range(1, args.grid_n+1):
        for servers in combinations_with_replacement(range(4), n):
            for requests in product(range(4), repeat=n):
                run(servers, requests, brute=(n <= 3))
    print("Four-point grid through n=%d: %d instances" % (args.grid_n, report['instances']))

    # Nonuniform spacing, negative scales, repeated cuts, very large ratios.
    run([0, 0, 4, 8, 12, 24, 24, 24, 28, 28, 28, 32, 40],
        [31, 0, 23, 18, 10, 10, 32, 1, 14, 12, 25, 19, 18], unit=10)
    assert report['repeated_in_run'] > 0
    for unit in (1, 10**35, 10**95):
        run([-10**80, -12, -11, 0, 1, 5, 5, 9, 10**53],
            [-8, 3, -3, 7, -5, 5, 9, 0, 1], unit=unit)
    run([0, 1, 10**60, 10**60+1], [0, 2, 10**60+1, 10**60], brute=True)
    run([-1, 0, 0, 0, 1], [0, -1, 1, 0, 0], brute=True)
    # The first input size using three pairs under the theorem's rule.
    # Process the colocated requests before any interior ones.
    s, r, _ = fixed_pair_example(4)
    run([200]*113+s, [200]*113+r)
    for _ in range(args.random):
        n = rng.randint(2, 16)
        unit = rng.choice([1, 8, 100, 10000])
        servers = rng.choices(range(-48, 49, 4), k=n)
        requests = rng.choices(range(-50, 51), k=n)
        # The analysis allows arbitrary positive m. Force several bands
        # even at small n to exercise the ordering argument.
        bands = rng.choice([None, None, 1, 3, 5])
        run(servers, requests, unit=unit, bands=bands, brute=(n <= 4))
    print("Seed %d: %d random instances, plus explicit stress cases" % (args.seed, args.random))

    for height in range(1, 7):
        servers, requests, targets = fixed_pair_example(height)
        n = len(servers)
        fixed = Online(servers, bands=1)
        assert [fixed.serve(r).server_id for r in requests] == targets
        A, W = run(servers, requests, bands=1)
        assert (A, W) == (5*n*height-6*(n-1), 5*(n-1)-1)
        run(servers, requests)
        run(servers, requests, bands=4, unit=37)
    print("Fixed-pair example: all prescribed decisions and costs through n=64")
    print("Passed %d instances, %d steps, %d enumerated profile families, "
          "%d minima of (11)." % (report['instances'], report['steps'],
                                   report['lattices_enumerated'], report['invariant_minima']))
    print("Observed %d long steps and %d repeated atom-level flips within runs."
          % (report['long'], report['repeated_in_run']))
    print("Finite checks only. The general bound is proved in the paper.")


if __name__ == '__main__':
    main()
