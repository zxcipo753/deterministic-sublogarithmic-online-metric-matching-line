#!/usr/bin/env python3
"""Finite checks of deterministic rounding and separate auxiliary examples.

Python 3.9+ with assertions enabled. See CHECKS.md for the scope of each test.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate, product
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Assertions are required")


class Node(NamedTuple):
    # side = 0 for empty midpoint, +1 for taking left, -1 for taking right
    profile: tuple
    cost: int
    side: int
    children: tuple


LEAF = Node((0,), 0, 0, ())


@lru_cache(None)
def prices(width, n):
    m = 1
    while m**3 < (2*n-1).bit_length():
        m += 1
    s = 0
    while 9**(s+1) <= width * 8**(s+1):
        s += 1
    k = s % m
    return 2*m + 4*k, 2*m + 4*k + 2, 8*m


def local308(profile, n):
    """Directly minimize one suffix cost inside a gap."""
    width = len(profile)
    mid = width // 2
    lo, hi, den = prices(width, n)

    def start(theta):
        increments = [den*(g < (x >= mid)) - theta for x, g in enumerate(profile)]
        # A shortest minimizing suffix follows the last maximal prefix.
        return max((s, k) for k, s in enumerate(accumulate(increments, initial=0)))[1]

    left = start(hi) >= mid
    right = start(lo) <= mid
    return 1 if left or not right else -1


def join(left, right, extra, policy):
    a, b = left.profile, right.profile
    assert len(a) == len(b)
    side = policy(a+b) if extra else 0
    assert not extra or side in (-1, 1)
    g = tuple(v + (side == 1) for v in a) + tuple(v - (side == -1) for v in b)
    return Node(g, left.cost+right.cost+len(a)*bool(extra), side, (left, right))


def all_trees(h, policy):
    nodes = [LEAF]
    for _ in range(h):
        nodes = [join(l, r, bit, policy) for l, r, bit in product(nodes, nodes, range(2))]
    return nodes


def global_dp(F, count, price, den):
    """Least minimizer by full dynamic programming on all unit cuts."""
    row = [(0, ()) for _ in range(count+1)]
    for f in F:
        nxt = []
        for y, best in enumerate(accumulate(row, min)):
            z = f-y
            nxt.append((best[0] + max(z*price, z*(price-den)), best[1]+(y,)))
        row = nxt
    return min(row)[1]


def sizes(H):
    copies = 4*H+4
    width = 2**H
    return copies, width, copies*(width+1)+3


def expand(counts):
    return [k for k, c in enumerate(counts) for _ in range(c)]


def physical(tree, H, offset=0, full_dp=True):
    """Generate input, recompute choices independently, check sorted completions."""
    copies, width, n = sizes(H)
    supplies = [copies]*(width+1)+[3]
    free = supplies.copy()
    req = [0]*len(free)
    spent = decisions = 0

    def visit(node, a):
        nonlocal spent, decisions
        if not node.children:
            return
        b = a+len(node.profile)
        m = (a+b)//2
        visit(node.children[0], a)
        visit(node.children[1], m)
        assert free[m] >= 2*H+4
        req[m] += free[m]
        free[m] = 0
        if node.side:
            assert all(not f for f in free[a+1:b])
            assert min(free[a], free[b]) >= 2*H+4
            req[m] += 1
            u = sum(free[:m+1])
            F = list(accumulate(s-r for s, r in zip(supplies, req)))[:-1]
            assert all(f < u for f in F[:a]) and all(f >= u for f in F[b:])
            assert 1 <= u <= sum(free)-1
            lo, hi, den = prices(b-a, n)
            if full_dp:
                L = global_dp(F, sum(free)-1, hi, den)[m-1] < u
                R = global_dp(F, sum(free)-1, lo, den)[m] >= u
            else:
                def suffix(theta):
                    k, best, val = len(F), 0, 0
                    for i in reversed(range(len(F))):
                        val += den*(F[i] < u) - theta
                        if val < best:
                            k, best = i, val
                    return k
                L, R = suffix(hi) >= m, suffix(lo) <= m
            decision = 1 if L or not R else -1
            assert decision == node.side
            free[a if decision == 1 else b] -= 1
            spent += m-a
            decisions += 1

    visit(tree, offset)
    assert spent == tree.cost
    got = tuple(accumulate(s-f-r for s, f, r in zip(supplies, free, req)))[:-1]
    stop = offset+len(tree.profile)
    assert got == (0,)*offset + tree.profile + (0,)*(width+1-stop)
    for j in (-1, 0, 1):
        final = [r+f for r, f in zip(req, free)]
        final[offset] -= j
        final[stop] += j
        assert min(final) >= 0 and sum(final) == n
        opt = sum(abs(s-r) for s, r in zip(expand(supplies), expand(final)))
        assert opt == sum(abs(g+j) for g in tree.profile)
    return decisions


def lines(nodes, R, z):
    ans = []
    for node in nodes:
        d = len(node.profile)
        u, v = (sum(abs(g+j) for g in node.profile) for j in (-z, 1-z))
        ans.append((Q(node.cost-R*u, d), Q(R*(u-v), d)))
    return ans


def at(line, t):
    return line[0]+line[1]*t


def top(ls, t):
    return max((at(line, t), k) for k, line in enumerate(ls))


def bends(ls):
    # Include irrelevant intersections too. This keeps the verification simple.
    T = {Q(0), Q(1)}
    for (a, b), (c, d) in product(ls, repeat=2):
        if b != d:
            t = Q(c-a, b-d)
            if 0 < t < 1:
                T.add(t)
    return sorted(T)


def curve(ls, T):
    return [top(ls, t)[0] for t in T]


def intersection(F, G):
    for t in bends(F+G):
        x, l = top(F, t)
        y, r = top(G, t)
        if x == y:
            return t, x, l, r
    raise AssertionError("No intersection")


def integral(T, Y):
    return sum((b-a)*(u+v)/2 for a, b, u, v in zip(T, T[1:], Y, Y[1:]))


def energy(T, Y):
    return sum((u-v)**2/(b-a) for a, b, u, v in zip(T, T[1:], Y, Y[1:]))


def potential(T, Y, R):
    slopes = [(v-u)/(b-a) for a, b, u, v in zip(T, T[1:], Y, Y[1:])]
    assert -R <= min(Y) <= max(Y) <= 0
    assert -R <= slopes[0] <= slopes[-1] <= R and slopes == sorted(slopes)
    return integral(T, Y)+2*(Y[0]+Y[-1])-energy(T, Y)/R


def compare(old, new, R):
    T = bends(old+new)
    y, z = curve(old, T), curve(new, T)
    diff = [b-a for a, b in zip(y, z)]
    assert min(diff) >= 0
    change = potential(T, z, R) - potential(T, y, R)
    assert change >= integral(T, diff)+energy(T, diff)/R
    if max(diff) >= Q(1, 2):
        assert change**2*64*R >= 1
    return change


def compact(H, R, policy):
    """Construct just one new block per level and propagate all copies."""
    family = [LEAF]
    total = 0
    for h in range(H):
        F, G = [lines(family, R, z) for z in range(2)]
        t, value, l, r = intersection(F, G)
        assert top(F, 0)[0] == top(G, 1)[0] == 0
        special = join(family[l], family[r], True, policy)
        family = [join(block, block, False, policy) for block in family] + [special]
        assert len(family) == h+2
        f, g = [lines(family, R, z) for z in range(2)]
        assert at((g if special.side == 1 else f)[-1], t) == value+Q(1, 2)
        if any(max(at(c, 0), at(c, 1)) > 0 for c in f+g):
            # The three-completion test already disproves the proposed bound.
            assert witness_ratio(family) > R
            return family, h
        gain = compare(F, f, R)+compare(G, g, R)
        assert gain > 0 and gain**2*64*R >= 1
        total += gain
    assert 0 < total <= 7*R
    return family, H


def witness_ratio(family):
    candidates = []
    for node in family:
        w = min(sum(abs(g+j) for g in node.profile) for j in (-1, 0, 1))
        if w:
            candidates.append(Q(node.cost, w))
        else:
            assert node.cost == 0
    return max(candidates, default=0)


def outside_history():
    """An actual drop of g from height 1 to 2, not just differing choices."""
    def cases(h, seen=False):
        if h == 0:
            yield LEAF, seen
            return
        for l, flag in cases(h-1, seen):
            for r, previous in cases(h-1, flag):
                for bit in (0, 1):
                    def decision(p):
                        return 1 if len(p) == 2 and not previous else -1
                    yield join(l, r, bit, decision), previous or bool(bit)

    vals = []
    for h in (1, 2):
        nodes = [a for a, _ in cases(h)]
        assert len(nodes) == 2**(2**h-1)
        assert witness_ratio(nodes) <= 8
        vals.append(top(lines(nodes, 8, 1), Q(1, 4))[0])
    assert vals == [Q(-7, 2), Q(-19, 4)]
    print("Outside history: g(1/4) decreases from", vals[0], "to", vals[1])


def active(ls):
    """Retain one maximizer per affine piece of the upper envelope."""
    ls = sorted(set(ls))
    T = bends(ls)
    return list({ls[top(ls, (s+t)/2)[1]] for s, t in zip(T, T[1:])})


def root_grid(T, curves):
    """Refine a common grid so signs are constant on each open piece."""
    extra = set()
    for y in curves:
        assert y[0] >= 0 >= y[-1]
        for a, b, u, v in zip(T, T[1:], y, y[1:]):
            if u*v < 0:
                extra.add(a+u*(b-a)/(u-v))
    return sorted(set(T) | extra)


def coupled_distance(T, y, z, rounds):
    """Exact integral over shared pivots until the first separation.

    y, z are sign bits on the open pieces of T. Only the initial common
    interval is used for this one-step test. It also checks the geometric
    contraction over the specified number of rounds.
    """
    dist = sum(b-a for a, b, u, v in zip(T, T[1:], y, z) if u != v)
    prob = 2*sum(max(0, min(b, Q(3, 4))-max(a, Q(1, 4)))
                 for a, b, u, v in zip(T, T[1:], y, z) if u != v)
    assert 0 <= prob <= min(1, 2*dist)
    assert Q(3, 4)**rounds <= Q(1, 2**(rounds//3))
    return dist


def position_checks():
    """Compare adjacent pairs of affine envelopes on small rows."""
    R = 16
    def graphs(start, h):
        def sub(a, k):
            if k == 0:
                return [LEAF]
            b = a+2**(k-1)
            def rule(p):
                return 1 if (b+3*a+(a>>1)+sum(p)+p[0])%5 < 2 else -1
            return [join(l, r, bit, rule)
                    for l, r, bit in product(sub(a, k-1), sub(b, k-1), range(2))]
        ns = sub(start, h)
        return tuple(active(lines(ns, R, z)) for z in (0, 1))

    def mean(curves):
        return [sum(col)/len(curves) for col in zip(*curves)]

    def diff(a, b):
        return [x-y for x, y in zip(a, b)]

    def interp(T, Y, x):
        for i, (a, b) in enumerate(zip(T, T[1:])):
            if a <= x <= b:
                return ((b-x)*Y[i]+(x-a)*Y[i+1])/(b-a)
        raise AssertionError(x)

    pairs = rows = nonmonotone = 0
    for start, h in product(range(12), (0, 1)):
        m = 4
        d = 2**h
        sets = [graphs(start+i*d, h) for i in range(m)]
        sets += [graphs(start+i*d, h+1) for i in range(m-1)]
        sets += [graphs(start, h+2)]
        T = bends([line for group in sets for ls in group for line in ls])
        F, G = [[curve(pair[z], T) for pair in sets] for z in (0, 1)]
        D = [diff(f, g) for f, g in zip(F, G)]
        P = [potential(T, f, R)+potential(T, g, R) for f, g in zip(F, G)]
        nonmonotone += sum(any(a < b for a, b in zip(y, y[1:])) for y in D)
        sums = [mean(D[i:i+2]) for i in range(m-1)]
        cuts = root_grid(T, D+sums)
        def signs(v):
            return [interp(T, v, (a+b)/2) >= 0 for a, b in zip(cuts, cuts[1:])]
        A, S = list(map(signs, D)), list(map(signs, sums))
        k = (m-1).bit_length()
        ts, gains = [], []
        for i in range(m-1):
            pairs += 1
            j, parent = i+1, i+m
            a, b = Q(0), Q(1)
            for repeat in range(3*k):
                pivot = a + (b-a)*Q(1+(repeat%3), 4)
                if interp(T, sums[i], pivot) >= 0:
                    a = pivot
                else:
                    b = pivot
            assert b-a <= Q(1, m)
            roots = [u for u in (cuts+[a,b]) if a <= u <= b and not interp(T, sums[i], u)]
            ts.append(min(roots))
            gain = P[parent]-(P[i]+P[j])/2
            gains.append(gain)
            x = diff(F[parent], mean(F[i:j+1]))
            y = diff(G[parent], mean(G[i:j+1]))
            assert min(x+y) >= 0
            B = max(x+y)
            assert gain >= integral(T, x)+integral(T, y)
            for u, v, a, b in zip(F[parent], G[parent], F[i], G[j]):
                assert 2*max(u, v) >= 1+a+b
            assert B**3 <= 16*R*gain**2
            lost = sum(b-a for a, b, u, v in zip(cuts, cuts[1:], A[i], A[j]) if u and not v)
            assert lost <= 2*gain
            for t in roots:
                assert Q(1, 2) <= B+interp(T, diff(D[j], D[i]), t)/4
        V = P[-1]-sum(P[:m])/m
        assert V >= 0
        travel = sum(abs(b-a) for a, b in zip(ts, ts[1:]))
        variations = sum(coupled_distance(cuts, u, v, 3*k) for u, v in zip(S, S[1:]))
        assert variations <= 2+8*sum(gains)
        # Observed deterministic pivots only, no pathwise claim for all pivots.
        assert travel <= 1+6*k*(2+8*sum(gains))
        Qs = [diff(row, mean(D[:m])) for row in D[:m]]
        assert sum(energy(T, q) for q in Qs) <= 2*m*R*V
        signed = sum(interp(T, diff(D[i+1], D[i]), t) for i, t in enumerate(ts))
        residual = signed-interp(T, Qs[-1], ts[-1])+interp(T, Qs[0], ts[0])
        assert residual**2 <= 2*m*R*V*travel
        rows += 1
    assert nonmonotone > 0
    print(f"Position-dependent tests: {pairs} adjacent pairs, {rows} four-block rows,"
          f" {nonmonotone} nonmonotone occurrences")


def cycling_types(H, n):
    m = 1
    while m**3 < (2*n-1).bit_length():
        m += 1
    # Retain 9**s exactly as the block length doubles.
    s, power, seq = 0, 1, []
    for h in range(1, H+1):
        old = s
        while power*9 <= 1 << (h+3*(s+1)):
            power *= 9
            s += 1
        assert s-old in (5, 6)
        assert power <= (1 << (h+3*s)) and power*9 > (1 << (h+3*(s+1)))
        seq.append(int(2*(s % m) <= m))
        if h <= 24:
            a, b, den = prices(2**h, n)
            assert seq[-1] == int(2*a <= den)
    return m, seq


def cycling_tests():
    for H in (10, 12, 13, 32, 100, 512, 1024, 4096, 8192, 16384):
        # At height 13, additional remote padding tests several complete groups.
        n = 2**27 if H == 13 else sizes(H)[-1]
        m, seq = cycling_types(H, n)
        saved = set()
        q = 0
        if H <= 13:
            empty, old = LEAF, None
            new = {}
            policy = lambda p: local308(p, n)
        for h, z in enumerate(seq, 1):
            if H <= 13:
                def copy(node):
                    return join(node, node, False, policy)
                new = {s: copy(v) for s, v in new.items()}
                l, r = (empty, empty) if old is None else (old[0], old[1])
                node = join(l, r, True, policy)
                assert node.side == 2*z-1
                bits = [z-g for g in node.profile]
                assert set(bits) == {0, 1} and sum(bits)*2 == len(bits)
                assert all(2*a <= b for b, a in enumerate(accumulate(bits), 1))
                assert 2*node.cost == (q+1)*len(bits)
                new[z] = node
                empty = copy(empty)
                if old is not None:
                    old = {s: copy(v) for s, v in old.items()}
            saved.add(z)
            if len(saved) == 2:
                saved.clear()
                q += 1
                if H <= 13:
                    old, new = new, {}
        if H <= 13:
            assert q and witness_ratio(list(old.values())) == q
            if H == 13:
                assert q >= 4
            if H == 10:
                for block in old.values():
                    physical(block, H, full_dp=False)
        if m >= 14:
            assert q >= H//((m+4)//5+1)
        print(f"Cycling H={H}, m={m}, complete groups={q}",
              "(profiles)" if H <= 13 else "(scales only)")



def graph_trials():
    """Longest runs of failed comparisons over all nested directed graphs."""
    def sinks(n, edges, mask):
        reach = [1 << v for v in range(n)]
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                reach[u] |= 1 << v
        for i in range(n):
            for u in range(n):
                if reach[u] >> i & 1:
                    reach[u] |= reach[i]
        ans = set()
        for v in range(n):
            if reach[0] >> v & 1 and all(
                    reach[w] == reach[v] for w in range(n) if reach[v] >> w & 1):
                ans.add(reach[v])
        assert ans
        return ans

    for n in range(1, 5):
        edges = [(u, v) for u in range(n) for v in range(n) if u != v]
        size = 1 << len(edges)
        S = [sinks(n, edges, mask) for mask in range(size)]
        longest = [0]*size
        nested = 0
        for mask in range(size):
            sub = mask
            while True:
                nested += 1
                # An old reachable sink is closed iff it is still a sink SCC.
                if S[sub].isdisjoint(S[mask]):
                    assert sub < mask
                    longest[mask] = max(longest[mask], longest[sub]+1)
                if not sub:
                    break
                sub = (sub-1) & mask
        assert nested == 3**len(edges)
        assert max(longest) == 2*n-2
        walk = list(range(n))+list(reversed(range(n-1)))
        mask = 0
        for u, v in zip(walk, walk[1:]):
            new = mask | 1 << edges.index((u, v))
            assert S[mask].isdisjoint(S[new])
            mask = new
        print(f"State graphs q={n}: {nested} nested pairs, longest failure chain {max(longest)}")


def trim_trials():
    """Use a maximal disjoint packing, including a cascading deletion."""
    from itertools import combinations
    families = [{(0, 1): [{0, 1}, {1, 2}], (1, 0): [{0}, {4}, {5}]},
                {(0, 1): [{0, 1}, {1, 2}, {6}, {7}, {8}],
                 (1, 0): [{0}, {4}, {5}, {9}, {10}]}]
    removed = set()
    M = 3
    while True:
        packs = {}
        sparse = None
        for graph_id, G in enumerate(families):
            for key, possible in G.items():
                taken = set()
                pack = []
                for w in possible:
                    if w.isdisjoint(removed) and w.isdisjoint(taken):
                        pack.append(w)
                        taken.update(w)
                if 0 < len(pack) < M:
                    sparse = taken
                    break
                if pack:
                    packs[graph_id, key] = pack
            if sparse:
                break
        if not sparse:
            break
        assert sparse.isdisjoint(removed)
        removed.update(sparse)
    assert removed == {0, 1, 4, 5, 9, 10}
    assert (0, (0, 1)) not in packs and (0, (1, 0)) not in packs
    assert (1, (0, 1)) in packs
    tests = 0
    for pack in packs.values():
        for r in range(M):
            for blocked in combinations(range(11), r):
                assert any(w.isdisjoint(blocked) for w in pack)
                tests += 1
    print(f"Witness pruning: {len(removed)} forbidden cuts, {tests} avoidance tests")


def reset_trials():
    """Two states, actual exhausted interiors, auxiliary trees and completions."""
    H, d = 3, 128
    copies = 4*H+4
    main = d*2**H
    supply = [copies]*(main+4*2**H+1)
    expanded = expand(supply)
    runs = paths = altered = wins = 0
    seen = {}

    def execute(node, offset, restore):
        free = supply.copy()
        req = [0]*len(free)
        state, cost, extras, returns = 1, 0, 0, 0
        used = set()

        def exhaust(i):
            assert free[i] >= 2*H+4
            req[i] += free[i]
            free[i] = 0

        def issue(a, b):
            nonlocal state, cost, extras
            mid = (a+b)//2
            assert not any(free[a+1:b]) and min(free[a], free[b]) > 1
            req[mid] += 1
            # Every positive request toggles the state.
            side = 1 if state == 0 else -1
            free[a if side == 1 else b] -= 1
            state ^= 1
            cost += mid-a
            extras += 1
            return side

        def restore_at(index):
            nonlocal returns
            if state:
                assert index not in used
                used.add(index)
                a = main+4*index+1
                exhaust(a+1)
                assert issue(a, a+2) == -1 and state == 0
                returns += 1

        def visit(t, left):
            if restore:
                assert state == 0
            a, b = d*left, d*(left+len(t.profile))
            if not t.children:
                for i in range(a+1, b):
                    exhaust(i)
                return ()
            m = (a+b)//2
            L = visit(t.children[0], left)
            if restore:
                restore_at(m//d)
            R = visit(t.children[1], m//d)
            exhaust(m)
            side = issue(a, b) if t.side else 0
            result = (L, R, side)
            if restore:
                key = (left, t)
                assert seen.setdefault(key, (result, state)) == (result, state)
            return result

        restore_at(0)
        choices = visit(node, offset)
        start, stop = d*offset, d*(offset+len(node.profile))
        counts = list(accumulate(s-f-r for s, f, r in zip(supply, free, req)))[:-1]
        assert sum(abs(x) for x in counts[main:]) == returns
        assert cost == d*node.cost+returns
        assert returns <= len(node.profile)
        assert all(len(set(counts[i:i+d])) == 1 for i in range(start, stop, d))
        g = tuple(counts[start:stop:d])
        if not restore:
            return choices
        good = False
        for j in (-1, 0, 1):
            final = [a+b for a, b in zip(req, free)]
            final[start] -= j
            final[stop] += j
            assert min(final) >= 0 and sum(final) == len(expanded)
            opt = sum(abs(a-b) for a, b in zip(expanded, expand(final)))
            local = d*sum(abs(x+j) for x in g)
            assert opt == local+returns
            # At R=1 check the margin transfer on all witnesses actually seen.
            if 8*(d*node.cost-local) > stop-start:
                assert d*node.cost > opt
                good = True
        return choices, returns, good

    for h in range(H+1):
        for tree in all_trees(h, lambda p: 1):
            for offset in range(0, 2**H, 2**h):
                choices, used, won = execute(tree, offset, True)
                altered += choices != execute(tree, offset, False)
                paths += used
                wins += won
                runs += 1
    assert altered and wins and paths > runs
    print(f"Return scripts: {runs} trees/locations, {paths} auxiliary blocks,"
          f" {3*runs} sorted completions, {altered} changed plays, {wins} margin witnesses")


def override_trials():
    """Label-level virtual pool, real pool and prefix injection optima."""
    from itertools import combinations, permutations

    def replay(servers, requests, order, center, c, marked):
        pairs = {i: i for i in range(len(servers))}
        vcost = rcost = pot = cnt = extra = 0
        for step, (v, r) in enumerate(zip(order, requests), 1):
            u = pairs[v]
            x = servers[u]
            real = list(pairs.values())
            cnt += r == center
            override = (r == center and cnt == c+1
                        and all(servers[i] != center for i in real)
                        and all(any(servers[i] == p for i in real)
                                for p in (r-1, r+1)))
            if override:
                y = min(i for i in real if servers[i] == r+(-1 if marked else 1))
                extra += 1
            else:
                y = min((i for i in real if min(r, x) <= servers[i] <= max(r, x)),
                        key=lambda i: (abs(r-servers[i]), i))
            if u != y:
                w = next(i for i in pairs if pairs[i] == y)
                pairs[w] = u
            del pairs[v]
            assert len(set(pairs.values())) == len(pairs)
            new = sum(abs(servers[i]-servers[j]) for i, j in pairs.items())
            cost = abs(r-servers[y])
            virtual = abs(r-servers[v])
            assert cost+new-pot <= virtual+2*override
            vcost += virtual
            rcost += cost
            pot = new
            assert rcost+pot <= vcost+2*extra
            if len(servers) <= 3:
                ordered = sorted(requests[:step])
                opt = min(sum(abs(a-b) for a, b in zip(ss, ordered))
                          for ss in combinations(servers, step))
                assert extra <= opt and rcost <= vcost+2*opt
        return rcost, vcost, extra

    cases = overrides = 0
    for req, order, flag in product(product([Q(i, 2) for i in range(5)], repeat=3),
                                     permutations(range(3)), (False, True)):
        _, _, e = replay((0, 1, 2), req, order, 1, 1, flag)
        overrides += e
        cases += 1
    assert overrides > 0
    c = 8
    servers = (0,)*c+(1,)*c+(2,)*c
    order = tuple(range(c, 2*c)) + tuple(range(c)) + tuple(range(2*c, 3*c))
    requests = (1,)*(c+1) + (0,)*(c-1) + (2,)*c
    assert sum(abs(a-b) for a, b in zip(servers, sorted(requests))) == 1
    assert replay(servers, requests, order, 1, c, False) == (3, 1, 1)
    assert replay(servers, requests, order, 1, c, True) == (1, 1, 1)
    print(f"Coupling: {cases} runs, {overrides} overrides, sharp costs 3 and 1")


def coded_trials():
    from itertools import combinations
    # Four codewords at b=2, distance 16. One bit per writer and reader.
    b = 2
    t = 16*b
    words = [0, 0xffff, 0xffff0000, 0xffffffff]
    def weight(x):
        return bin(x).count('1')
    assert 2**17 < 3**12
    corruptions = 0
    for u in words:
        for r in range(b+1):
            for indices in combinations(range(t), r):
                noisy = u ^ sum(1 << j for j in indices)
                assert min(words, key=lambda w: weight(noisy ^ w)) == u
                corruptions += 1
    for u, v in combinations(words, 2):
        assert weight(u ^ v)-2*b > 2*b
    # Count every closed integer interval, including its endpoints.
    triples = [set(range(4*i, 4*i+3)) for i in range(2*t)]
    for a, z in combinations(range(8*t), 2):
        touches = sum(any(a <= x <= z for x in triple) for triple in triples)
        assert touches <= z-a
    print(f"Permanent registers: {corruptions} decoded words, {8*t*(8*t-1)//2} intervals")



def error_trials():
    """Check perturbed joins with then without an extra midpoint."""
    H, R, q = 14, 1, 3
    epsilon = Q(1, 32*R*q*(H+1))
    delta = R*q*epsilon/2
    assert H*delta < Q(1, 64)
    depth = H-1
    # A single bottom decision changes at each hypothetical replacement.
    # Each such change affects exactly two unit cuts out of 8192.
    def tree(changed):
        level = [join(LEAF, LEAF, True, lambda g: -1 if i < changed else 1)
                 for i in range(2**(depth-1))]
        while len(level) > 1:
            level = [join(x, y, False, None) for x, y in zip(level[::2], level[1::2])]
        return level[0]

    def shifted(tree):
        return [Q(sum(abs(x+j) for x in tree.profile), len(tree.profile))
                for j in (-1, 0, 1)]

    def score(tree, z, t):
        return at(lines([tree], R, z)[0], t)+(len(tree.profile).bit_length()-1)*delta

    blocks = [tree(i) for i in range(q+1)]
    rows = list(map(shifted, blocks))
    errors = [max(abs(v-u) for u, v in zip(a, b)) for a, b in zip(rows, rows[1:])]
    assert 0 < min(errors) <= max(errors) <= epsilon
    assert max(abs(v-u) for u, v in zip(rows[0], rows[-1])) == sum(errors)
    checks = improved = 0
    for right, observed in ((blocks[0], blocks[-1]), (blocks[-1], blocks[0])):
        left = blocks[1]
        for s in (-1, 0, 1):
            parent = join(left, observed, bool(s), lambda g: s)
            for z, t in product(([int(s == 1)] if s else [0, 1]), (Q(0), Q(1))):
                base = (score(left, 0 if s else z, t)+score(right, 1 if s else z, t)
                        + bool(s))/2
                slack = score(parent, z, t)-base
                assert 0 <= slack <= 2*delta
                improved += slack < delta
                checks += 1
    assert improved
    print(f"Comparison errors: {len(errors)} replacements, {checks} endpoint checks,"
          f" {improved} would lose without compensation")


def tent_trials():
    """Full reader gaps, actual sorted completions and a multi-reader dual price."""
    tests = 0
    for d in (2, 4, 16, 64):
        c = 8
        count = 3
        size = count*(d+2)
        servers = [c]*size
        starts = [k*(d+2) for k in range(count)]
        centers = [a+d//2 for a in starts]
        price = [sum(max(0, d//2-abs(x-m)) for m in centers) for x in range(size)]
        assert min(price) == 0 and max(abs(u-v) for u, v in zip(price, price[1:])) == 1
        for bits in product((-1, 1), repeat=count):
            free = servers.copy()
            requests = [0]*size
            for a, s in zip(starts, bits):
                for i in range(a+1, a+d):
                    requests[i] = c
                    free[i] = 0
                requests[a+d//2] += 1
                free[a if s == 1 else a+d] -= 1
            assert sum(p*(r-c) for p, r in zip(price, requests)) == count*d//2
            profile = list(accumulate(c-u-r for u, r in zip(free, requests)))
            for a, s in zip(starts, bits):
                assert sum(abs(g+1) for g in profile[a:a+d]) == (2+s)*d//2
            for j in (-1, 0, 1):
                final = [r+f for r, f in zip(requests, free)]
                for a in starts:
                    final[a] -= j
                    final[a+d] += j
                optimum = sum(abs(x-y) for x, y in zip(expand(servers), expand(final)))
                assert min(final) >= 0 and sum(final) == sum(servers)
                assert optimum == sum(sum(abs(x+j) for x in profile[a:a+d]) for a in starts)
                assert optimum >= count*d//2
                tests += 1
    print(f"Large readers: {tests} shifted completions and tent bounds")


def width_distances(n, edges):
    # None denotes infinity, including for pairs unreachable from the start.
    d = [[0 if i == j else None for j in range(n)] for i in range(n)]
    for i, j, w in edges:
        if w is not None:
            assert w > 0 and i != j
            d[i][j] = w
    for k, i, j in product(range(n), repeat=3):
        if d[i][k] is not None and d[k][j] is not None:
            z = d[i][k]+d[k][j]
            if d[i][j] is None or z < d[i][j]:
                d[i][j] = z
    return d


def descending_center(d, H, den):
    """Check the construction for e = 1/den, including discarded heights."""
    assert den >= 16
    n = len(d)
    b = (4*den-1).bit_length()

    def ball(x, radius, divisor=1):
        return {v for v, a in enumerate(d[x]) if a is not None and a*divisor <= radius}

    x, h = 0, H
    discarded, shrinks, two_step, kept = set(), 0, 0, 0
    while h >= 0:
        s = 4 << h
        U = ball(x, 4*s)
        Y = ball(x, 2*s)
        small = {v: ball(v, s, den) for v in Y}
        assert all(B <= U for B in small.values())
        jump = next((v for v in sorted(Y) if 4*len(small[v]) <= 3*len(U)), None)
        if jump is not None:
            discarded.update(range(h-b+1, h+b+1))
            shrinks += 1
            # Even the final negative index defines a nonempty small ball.
            nxt = ball(jump, 4*s, 1 << b)
            assert nxt <= small[jump] and 4*len(nxt) <= 3*len(U)
            h -= b
            x = jump
        else:
            z = max(sorted(U), key=lambda u: sum(u in B for B in small.values()))
            centers = {v for v in Y if z in small[v]}
            assert 16*len(centers) > 9*len(U)
            for v in Y:
                assert small[v] & centers
                assert d[v][z]*den <= 2*s
                two_step += (z not in small[v])
            assert ball(z, 2*s) <= U
            x = z
            h -= 1
    assert 4**shrinks <= n*3**shrinks
    assert d[0][x] <= 16*(1 << H)
    for h in range(H+1):
        if h not in discarded:
            kept += 1
            for v in ball(x, 4 << h):
                assert d[v][x] is not None and d[v][x]*den <= 32 << h
    assert kept >= H+1-2*b*shrinks
    return shrinks, two_step, kept


def scale_trials():
    arcs = [(i, j) for i, j in product(range(3), repeat=2) if i != j]
    graphs = shrinks = kept = two_step = 0
    for weights in product((None, 1, 29, 512), repeat=len(arcs)):
        d = width_distances(3, [(i, j, w) for (i, j), w in zip(arcs, weights)])
        a, b, c = descending_center(d, 14, 19)
        shrinks += a
        kept += c
        graphs += 1
    # Complete digraph minus a directed cycle, one missing out-neighbor each.
    for n in range(5, 12):
        d = width_distances(n, [(i, j, 1) for i, j in product(range(n), repeat=2)
                               if j not in (i, (i+1) % n)])
        a, b, c = descending_center(d, 12, 64)
        assert b > 0
        two_step += b
    assert shrinks and kept and graphs == 4096
    print(f"Directed returns: {graphs} graphs, {shrinks} shrinks, {kept} retained heights,"
          f" {two_step} indirect returns on seven further graphs")

    failures = 0
    for m, a in product(range(1, 6), range(1, 8)):
        costs = [2 << (a*i) for i in range(m)]
        n = 1 << m
        d = width_distances(n, [(x, x ^ (1 << i), costs[i])
                                for x, i in product(range(n), range(m))])
        for x, y in product(range(n), repeat=2):
            assert d[x][y] == sum(w for i, w in enumerate(costs) if (x ^ y) >> i & 1)
        for x, h in product(range(n), range(1, a*m+1)):
            v = x ^ (1 << ((h-1)//a))
            assert d[x][v] <= 1 << h and d[v][x]*(1 << a) > 1 << h
            failures += 1
        descending_center(d, a*m+20, 32 << a)
    print(f"Weighted bits: 35 cubes, {failures} center/height failures")


def optimized_trials():
    """Same set of affine options after reordering, different fixed scripts."""
    R = 8

    def play(flag, order, a, b, root):
        left = join(LEAF, LEAF, a, lambda _: 1)
        right = join(LEAF, LEAF, b, lambda _: -1)
        return join(left, right, root, lambda _: 1 if order ^ flag else -1)

    menus = []
    for flag in (0, 1):
        nodes = [play(flag, *p) for p in product(range(2), repeat=4)]
        menus.append([lines(nodes, R, z) for z in (0, 1)])
    changed = 0
    for z in (0, 1):
        l, r = menus[0][z], menus[1][z]
        assert sorted(l) == sorted(r)
        changed += sum(a != b for a, b in zip(l, r))
    assert changed
    # Fix the traversal order, which fixes the direction of any root extra.
    wrong_order = [play(0, 1, *p) for p in product(range(2), repeat=3)]
    # Test strict improvement somewhere on the envelope for some fixed order.
    losses = 0
    for z in (0, 1):
        restricted = lines(wrong_order, R, z)
        for t in bends(menus[0][z]):
            losses += top(menus[0][z], t)[0] > top(restricted, t)[0]
    assert losses
    print(f"Reoptimization: {changed} changed indexed scores, identical affine menus,"
          f" {losses} strict losses when order is fixed")


def forest_trials():
    """Maximize over a restricted family with disjoint returns between roots.

    Each main root has just one optional midpoint. Its unit descendants have
    no extras. A positive choice advances a three-state register. Auxiliary
    length-two extras can advance it too. V is computed independently by
    enumeration and by recursively optimizing the suffix.
    """
    H, R = 36, 2
    d = 1 << (H-2)
    den = 2**18 * H**3
    kap = R*H
    tau, delta = Q(1, 4096*H), Q(1, 256*H)
    assert 4*den <= 32*d and 4*tau + 32*(kap+tau)*Q(1, den) <= delta
    # The reference is state 0. States 1 and 2 return via two and one edges.
    def extra(s, bit):
        return (1 if s == 0 else -1) if bit else 0

    def unit(side, z, t):
        g = (int(side == 1), -int(side == -1))
        return (d//2)*(bool(side)-R*sum((1-t)*abs(x-z)+t*abs(x+1-z) for x in g))

    @lru_cache(None)
    def menu(s, indices, t, allow):
        if not indices:
            return (Q(0), ())
        best = []
        for a in range(3 if allow else 1):
            state = (s+a) % 3
            for bit in (0, 1):
                side = extra(state, bit)
                val, path = menu((state+bit) % 3, indices[1:], t, True)
                best.append((val+unit(side, indices[0], t)-2*a*kap, ((a, side),)+path))
        return max(best)

    # Compare a separate exhaustive forward enumeration against the suffix DP.
    for s, indices, t in product(range(3), product(range(2), repeat=3),
                                  (Q(0), Q(1, 3), Q(1))):
        opts = []
        for schedule in product(product(range(3), range(2)), repeat=3):
            state, score = s, 0
            for (a, bit), z in zip(schedule, indices):
                state = (state+a) % 3
                score += unit(extra(state, bit), z, t)-2*kap*a
                state = (state+bit) % 3
            opts.append(score)
        assert max(opts) == menu(s, indices, t, True)[0]

    trials = losses = returns = completed = 0
    # A real small grid and a scaled replay. At large d the unlisted sites
    # are balanced by all their coincident requests, contributing zero flow.
    def physical_row(path, w, root_bit):
        nonlocal completed
        copies = 4*H+4
        # Four equal children, omit extras at the two skipped middle nodes.
        base = 4*w+2
        aux = [base+4*i for i in range(8)]
        sites = set(range(0, 4*w+1)) if w <= 16 else set(range(0, 4*w+1, w//2))
        for a in aux:
            sites.update((a, a+1, a+2))
        sites = sorted(sites)
        free = {x: copies for x in sites}
        req = dict.fromkeys(sites, 0)
        state, cost, used = 0, 0, 0

        def exhaust(x):
            assert free[x] > 0
            req[x] += free[x]
            free[x] = 0

        def cross(a, b):
            nonlocal cost, state
            mid = (a+b)//2
            assert all(not free[x] for x in sites if a < x < b)
            assert min(free[a], free[b]) >= 2*H+4
            side = extra(state, 1)
            state = (state+1) % 3
            free[a if side == 1 else b] -= 1
            req[mid] += 1
            cost += mid-a
            return side

        for i, (cnt, side) in enumerate(path):
            for _ in range(cnt):
                start = aux[used]
                used += 1
                exhaust(start+1)
                cross(start, start+2)
            # Consecutive levels are exhausted from the smallest gaps upward.
            for j in range(1, w.bit_length()):
                stride = 1 << j
                for x in sites:
                    if i*w < x < (i+1)*w and (x-i*w) % stride == stride//2:
                        exhaust(x)
            if side:
                assert cross(i*w, (i+1)*w) == side
        assert free[w] and free[3*w] and free[2*w]
        for mid in (w, 3*w, 2*w):
            exhaust(mid)
        parent = cross(0, 4*w) if root_bit else 0
        assert cost == used + (w//2)*sum(bool(side) for _, side in path)+2*w*root_bit
        g = []
        for _, side in path:
            g.extend((int(side == 1), -int(side == -1)))
        g = [x+int(i < 4 and parent == 1)-int(i >= 4 and parent == -1)
             for i, x in enumerate(g)]
        supplies = [x for x in sites for _ in range(copies)]
        for shift in (-1, 0, 1):
            final = {x: req[x]+free[x] for x in sites}
            final[0] -= shift
            final[4*w] += shift
            assert min(final.values()) >= 0
            requests = [x for x in sites for _ in range(final[x])]
            assert len(requests) == len(supplies)
            opt = sum(abs(x-y) for x, y in zip(requests, supplies))
            assert opt == used+(w//2)*sum(abs(x+shift) for x in g)
            completed += 1
        return parent, g, cost-used, used

    for indices, t in product(product(range(2), repeat=4), (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))):
        val, path = menu(0, indices, t, False)
        separate = sum(menu(0, (z,), t, False)[0] for z in indices)
        assert val >= separate-3*delta*d
        assert not path[0][0]
        assert val == sum(unit(side, z, t)-2*kap*a for z, (a, side) in zip(indices, path))
        losses += (val < separate)
        returns += sum(a for a, side in path)
        for s in range(3):
            assert menu(s, indices, t, True)[0] >= val-2*((-s) % 3)*kap
        trials += 1
        if indices in ((0, 0, 0, 0), (1, 1, 1, 1), (0, 0, 1, 1)):
            bit = int(indices[0] != indices[-1])
            small = physical_row(path, 8, bit)
            side, g, maincost, paid = physical_row(path, d, bit)
            assert small[:2] == (side, g)
            z = int(side == 1) if bit else indices[0]
            result = maincost-2*kap*paid-R*(d//2)*sum(
                (1-t)*abs(x-z)+t*abs(x+1-z) for x in g)
            assert result == val+2*d*bit
    assert losses and returns
    print(f"Forest menus: 72 exhaustive suffix comparisons, {trials} four-root values,"
          f" {losses} strict losses, {returns} auxiliary extras, {completed} completions")


def representative_trials():
    """Test both directions of the optimized-score obstruction to merging."""
    from itertools import combinations
    from math import comb
    bits, depth = 8, 3
    count = 0
    for R in (1, 2, 9):
        tau = Q(1, 4096*8)
        def reader(bit, j):
            g = (1, 0) if bit else (0, -1)
            return max(-2*R, 1-R*sum(abs(v+j) for v in g))

        family = {frozenset(a) for r in range(depth+1)
                  for a in combinations(range(bits), r)}
        assert len(family) == sum(comb(bits, d) for d in range(depth+1))
        for prev in family:
            if len(prev) == depth:
                continue
            for i in set(range(bits))-prev:
                updated = prev | {i}
                good = []
                for target in family:
                    if len(target) > len(updated):
                        continue
                    worst = max(reader(k in target, j)-reader(k in updated, j)
                                for k, j in product(range(bits), (-1, 1)))
                    assert worst == (R+1 if target != updated else 0)
                    if worst <= 2*tau:
                        good.append(target)
                    count += 1
                assert good == [updated]
    print(f"One-way score comparisons: {count} candidate representatives, unique string")


def parameter_trials():
    """Check both grid budgets and rational bounds dominating radical terms."""
    for H in (32, 128, 512):
        D, W = 2**H, 2**(2*H+1)
        q = D  # Test the largest register size in this range.
        assert 32*D*q+16*D**2*q**2*D**12 <= D**18
        assert (D**18+1)*(D**6+1) < D**30
        assert D**6+4*D*D**6*(H+1)*q**2 < D**12
        assert (4*W+3)*32*W*q + 16*W**2*q**2*W**16 <= W**21
        assert (W**21+1)*(W**6+1) < D**60
        assert (4*W+3)*(W**6+4*W*W**6*(H+1)*q**2) < W**16
        assert W**3*(W**2+3*W) < W**6
        assert D**2 > 1000*(H+1)*H**2
    # Largest three-term bound, substituting H >= 2^22 k R^(3/2),
    # k <= 8 sqrt(R) and k >= 1. Each term is below 1/16.
    assert Q(8192, 2**22)**2 < Q(1, 16)**3
    assert Q(3328*8, 4*2**22) < Q(1, 16)**2
    assert Q(4096, 2**22) < Q(1, 16)
    print("Grid budgets: 3 sizes, both layouts, 3 radical estimates")


def spatial_trials():
    """Check the rounded spacing, row slack and actual shifted completions."""
    tests = 0
    for H, R in product((32, 48, 90), (1, 2, 11)):
        D = 2**H
        gamma, delta = Q(1, 2**14*R*H), Q(1, 256*H)
        k = (64*R-1).bit_length()
        L, gaps = [D], []
        for h in range(H):
            g = 2*(-(-gamma*L[h]//2))
            assert gamma*L[h] <= g <= 2*gamma*L[h]
            gaps.append(g)
            L.append(2*L[h]+g)
            assert D << (h+1) <= L[-1] <= D << (h+2)
        for h in range(H):
            for j in range(1, H-h+1):
                m = 1 << j
                assert m*L[h]+(m-1)*gaps[h] <= L[h+j]
                rho = Q(m*L[h], L[h+j])
                assert rho >= 1-j*gamma
                assert delta+(R+Q(1, 8))*(1-rho) <= 2*delta*j
                if j == k:
                    span = sum(2**(j-1-i)*gaps[h+i] for i in range(j))
                    assert m*L[h]+span == L[h+j]
                tests += 1
    # Use smaller lengths with an intentionally enlarged spacing for replay.
    # Flush descendants leave gaps 2, 4, 2. A flat row has gaps 2, 2, 2
    # and a trailing uncovered segment of length two.
    w, length, copies = 4, 24, 20
    cases = fills = 0
    for starts in ((0, 6, 14, 20), (0, 6, 12, 18)):
        occupied = {x for a in starts for x in range(a, a+w)}
        for bits, root in product(product((-1, 0, 1), repeat=4), (-1, 0, 1)):
            if root and starts[2] == 12:
                continue  # Flat row used only for variance, without a root extra.
            free, req = [copies]*(length+1), [0]*(length+1)
            depth = [0]*length
            def exhaust(x):
                assert free[x]
                req[x] += free[x]
                free[x] = 0

            def assign(a, b, side):
                mid = (a+b)//2
                assert not any(free[a+1:b]) and min(free[a], free[b]) >= 2
                if side:
                    req[mid] += 1
                    free[a if side == 1 else b] -= 1
                    for i in range(a, b):
                        depth[i] += 1

            for a, s in zip(starts, bits):
                for i in (a+1, a+3, a+2):
                    exhaust(i)
                assign(a, a+w, s)
            flow = list(accumulate(copies-f-r for f, r in zip(free, req)))[:-1]
            assert not any(flow[x] for x in range(length) if x not in occupied)
            for i in range(1, length):
                if i != length//2 and free[i]:
                    exhaust(i)
            if free[length//2]:
                exhaust(length//2)
            assign(0, length, root)
            assert max(depth) <= 2
            actual = list(accumulate(copies-f-r for f, r in zip(free, req)))[:-1]
            for z in ((int(root == 1),) if root else (0, 1)):
                for t in (0, 1):
                    shift = t-z
                    final = [a+b for a, b in zip(free, req)]
                    final[0] -= shift
                    final[-1] += shift
                    assert min(final) >= 0 and sum(final) == copies*(length+1)
                    opt = sum(abs(x-y) for x, y in zip(expand(final), expand([copies]*(length+1))))
                    assert opt == sum(abs(g+shift) for g in actual)
                    covered = 0
                    for x in range(length):
                        if x in occupied:
                            index = int(x >= length//2) if root else z
                            assert actual[x]+shift == flow[x]+t-index
                            covered += abs(flow[x]+t-index)
                        else:
                            assert abs(actual[x]+shift) <= 1
                            fills += 1
                    assert 0 <= opt-covered <= length-len(occupied)
                    cases += 1
    print(f"Spatial gaps: {tests} length pairs, {cases} sorted completions,"
          f" {fills} uncovered cut checks")


def packing_parameters():
    """Test row bounds, grid sizes and covered lengths by height."""
    from math import isqrt
    checked = 0
    for s in range(1, 13):
        B = 1 << s
        other = [B >> j for j in range(1, s+1)]
        assert sum(other)+1 == B and B//2-1 == sum(other[1:])
        assert sum(j*x for j, x in enumerate(other, 1))+s+1 <= 3*B
        for M in (2, 4, 16, 35, 169, 1024):
            k = (64*M-1).bit_length()
            assert k*k <= 64*M
            # Round the square roots down before testing the three bounds.
            g = (1 << 20)*(B*M*isqrt(M)+k*M*isqrt(B*M))
            assert Q(1024**2*B**2*M**3, g*g) < Q(1, 16**3)
            assert Q(4*k*k*M, g) < Q(1, 16**2)
            assert Q(320**2*k*k*B*M**3, g*g) < Q(1, 16**2)
            checked += 1
    for H in (32, 64, 512):
        D, q = 1 << H, 1 << H
        assert (4*D**2+3)*32*D*q+16*D**2*q*q*D**15 <= D**21
        assert (D**21+1)*(D**6+1) < D**40
        assert D**3*(3*D**2+D) <= D**6
        assert (4*D**2+3)*(D**6+4*D*D**6*(H+1)*q*q) < D**15
        assert Q(7, 64)*D**3/(3*(H+1)) > 16*H*H*D
    # Count the covered length by height without expanding the layout.
    for s in range(5, 11):
        B = 1 << s
        h, p, r = B*B, B*s, isqrt(B)
        assert h-1-p*s >= 2
        covered = 1-Q(B-1, B)**p
        for d in (1, 2, h-1):
            lb = (covered*min(d, h-1-p*s)-Q(r*d, B))/2
            assert 0 < lb <= Q(d, 2)
            if d == 2:
                assert lb > Q(1, 2)
    print(f"Packing parameters: {checked} row bounds, 3 grids, 18 loss bounds")


def packing_curves():
    """Exact potential insertion for a small family of two-option roots."""
    R = 8
    counts = strict = 0

    def add(a, b):
        return a[0]+b[0], a[1]+b[1]

    def scaled(a, d):
        return a[0]*d, a[1]*d

    @lru_cache(None)
    def singles(x, n, z):
        # Total, not normalized. No extra, or just the top midpoint.
        blank = (-R*z*n, R*(2*z-1)*n)
        if n == 1:
            return (blank,)
        sign = 1 if ((x+1)*7+n.bit_length()) % 5 < 2 else -1
        v = (int(sign == 1), -int(sign == -1))
        w = [sum(abs(a-z+j) for a in v) for j in range(2)]
        extra = scaled((1-R*w[0], R*(w[0]-w[1])), n//2)
        return (blank, extra)

    for gamma, B in ((0, 2), (1, 4), (2, 8), (3, 8)):
        @lru_cache(None)
        def pack(x, n, z, limit):
            # Split at a largest tile. Both subwindows must have their
            # own margins since their tiles are no larger than this one.
            options = {(-R*z*n, R*(2*z-1)*n)}
            size = 2
            while size <= limit and (2*gamma+1)*size <= n:
                for a in range(gamma*size, n-(gamma+1)*size+1):
                    for l, r in product(pack(x, a, z, size),
                                        pack(x+a+size, n-size-a, z, size)):
                        for u in singles(x+a, size, z):
                            options.add(add(add(l, r), u))
                size *= 2
            return tuple(active([(Q(a), Q(b)) for a, b in options]))

        @lru_cache(None)
        def pv(x, n, second):
            val = 0
            for z in (0, 1):
                ls = set(pack(x, n, z, n))
                if second:
                    ls.update(singles(x, n, z))
                ls = [scaled(a, Q(1, n)) for a in ls]
                grid = bends(ls)
                val += potential(grid, curve(ls, grid), R)
            return val

        for x, size in product(range(4), (2, 4)):
            n = B*size
            mid = x+n//2
            terms = [(x, n//2, False), (mid, size, True)]
            right = mid+size
            width = n//4
            while right < x+n:
                terms.append((right, width, False))
                right += width
                width //= 2
            assert right == x+n and sum(w for _, w, _ in terms) == n
            for z in (0, 1):
                big = pack(x, n, z, n)
                small = [pack(y, w, z, w)+(singles(y, w, z) if flag else ())
                         for y, w, flag in terms]
                for t in bends(list(big)+[a for group in small for a in group]):
                    assert top(big, t)[0] >= sum(top(group, t)[0] for group in small)
            assert n*pv(x, n, False) >= sum(w*pv(y, w, flag) for y, w, flag in terms)
            mean = (pv(mid, size//2, False)+pv(mid+size//2, size//2, False))/2
            assert pv(mid, size, True) >= pv(mid, size, False) >= mean
            strict += pv(mid, size, True) > pv(mid, size, False)
            counts += 1
    assert strict
    print(f"Packing potentials: {counts} insertions, {strict} strict gains on the middle tile")


def packing_loss_trials():
    """Optimize the packing score on length 32 at t=1/2 over all interleavings."""
    from itertools import permutations
    R, w, gamma, d, copies = 5, 16, 1, 2, 24
    N = 2*w
    # Distinguished intervals [8,12] and [20,24], reflected about 16.
    tests = completions = prefix_checks = 0

    def rule(a, b, order):
        wrong = 1 if b <= w else -1
        for x in (8, 20):
            if (a, b) == (x, x+4):
                first = next(i for i in order if a < i < b)
                return (1 if first < x+2 else -1) if first != x+2 else wrong
            if (a, b) == (x, x+2):
                return -1
            if (a, b) == (x+2, x+4):
                return 1
        return wrong

    def opt_prefix(req):
        # Exact sorted injection after cancelling common labels.
        a = expand([max(copies-r, 0) for r in req])
        b = expand([max(r-copies, 0) for r in req])
        dp = [0]+[10**6]*len(b)
        for x in a:
            for i in range(len(b), 0, -1):
                dp[i] = min(dp[i], dp[i-1]+abs(x-b[i-1]))
        return dp[-1]

    def all_orders(x, size):
        for order in permutations(range(x+1, x+size)):
            avail = set(range(x, x+size+1))
            eligible = []
            for site in order:
                avail.remove(site)
                a = max(y for y in avail if y < site)
                b = min(y for y in avail if y > site)
                if a+b == 2*site:
                    eligible.append((site, a, b))
            for bits in product((0, 1), repeat=len(eligible)):
                yield order, [p for p, bit in zip(eligible, bits) if bit]

    @lru_cache(None)
    def options(x, size):
        nonlocal tests, completions, prefix_checks
        # Key = length counted before the switch, first gap after it.
        # Value = best *total* improvement above the empty score for z=0,1.
        ans = {}
        for order, gaps in all_orders(x, size):
            for split in range(len(gaps)+1):
                req = [0]*(size+1)
                free = [copies]*(size+1)
                depth = [0]*size
                accepted = spent = count = 0
                for site in order:
                    i = site-x
                    assert free[i] > 0
                    req[i] += free[i]
                    free[i] = 0
                    if count >= len(gaps) or gaps[count][0] != site:
                        continue
                    _, a, b = gaps[count]
                    assert min(free[a-x], free[b-x]) and not any(free[a-x+1:b-x])
                    wrong = 1 if b <= w else -1
                    side = rule(a, b, order) if count < split else wrong
                    if count < split:
                        accepted += b-a
                    for j in range(a-x, b-x):
                        depth[j] += 1
                    req[i] += 1
                    free[(a if side == 1 else b)-x] -= 1
                    spent += (b-a)//2
                    count += 1
                    assert 2*spent <= d*(1 << d)*opt_prefix(req)
                    prefix_checks += 1
                assert count == len(gaps) and max(depth) <= d
                prof = list(accumulate(copies-r-u for r, u in zip(req, free)))[:-1]
                for j in (-1, 0, 1):
                    final = [r+f for r, f in zip(req, free)]
                    final[0] -= j
                    final[-1] += j
                    assert sum(final) == copies*(size+1)
                    cost = sum(abs(k//copies-z) for k, z in enumerate(expand(final)))
                    assert cost == sum(abs(g+j) for g in prof)
                    completions += 1
                gain = tuple(spent-R*sum(max(0, z-1-g, g-z) for g in prof) for z in (0, 1))
                assert max(gain) <= size*(size.bit_length()-1)//2
                after = (gaps[split][2]-gaps[split][1]) if split < count else 0
                key = (accepted, after)
                ans[key] = tuple(map(max, zip(ans.get(key, gain), gain)))
                tests += 1
        return ans

    def placements(start):
        # Unit roots need no requests and have the empty value.
        candidates = [(x, size) for size in (2, 4)
                      for x in range(start+gamma*size, start+w-(gamma+1)*size+1)]
        def rec(done, remaining):
            yield done
            for i, (x, size) in enumerate(remaining):
                if all(max(x-a-b, a-x-size) >= gamma*min(size, b) for a, b in done):
                    yield from rec(done+((x, size),), remaining[i+1:])
        return list(rec((), candidates))

    def isolated(item, z):
        return max(v[z] for (p, q), v in options(*item).items() if not q)

    def side_menus(start, z):
        menus = []
        for layout in placements(start):
            table = {(0, 0): 0}
            for item in layout:
                updated = {}
                for (p, q), val in table.items():
                    for (u, v), gains in options(*item).items():
                        key = (p+u, max(q, v))
                        updated[key] = max(updated.get(key, -10**6), val+gains[z])
                table = updated
            assert max(v for (p, q), v in table.items() if not q) == sum(
                isolated(item, z) for item in layout)
            menus.append((layout, table))
        return menus

    def best_by_state(menus):
        out = {}
        for layout, table in menus:
            for key, val in table.items():
                out[key] = max(out.get(key, val), val)
        return out

    sides = {(i, z): side_menus(i*w, z) for i, z in product((0, 1), repeat=2)}
    gains = {key: max(v for (_, q), v in best_by_state(ms).items() if not q)
             for key, ms in sides.items()}
    assert gains[0, 0] == gains[1, 1] and gains[0, 1] == gains[1, 0]
    assert isolated((8, 4), 0) == isolated((8, 4), 1) == 4
    left, right = sides[0, 0], sides[1, 1]
    separate = gains[0, 0]+gains[1, 1]
    small = 0
    losses = []
    for r in (1, 2, 3):
        budget = r*d*4
        # All accepted prefixes can be scheduled first. If any suffix
        # remains, some first suffix gap must exceed the leftover budget.
        def joint(A, B):
            return max(a+b for (u, v), a in A.items() for (x, y), b in B.items()
                       if u+x <= budget and (not max(v, y) or u+x+max(v, y) > budget))
        value = joint(best_by_state(left), best_by_state(right))
        for (L, a), (J, b) in product(left, right):
            if len(L)+len(J) <= r:
                val = sum(isolated(i, 0) for i in L)+sum(isolated(i, 1) for i in J)
                assert joint(a, b) == val
                small += 1
        loss = Q(separate-value, N)
        assert 0 <= value <= budget and loss <= Q(d, 2)
        assert loss >= (Q(1, 4)*2-Q(r*d, 4))/2
        losses.append(loss)
    assert losses == [Q(1, 8), 0, 0]
    print(f"Packing game: {len(left)} x {len(right)} layouts, {small} small-list equalities,"
          f" losses {', '.join(map(str, losses))}")
    print(f"Switching rule: {tests} local split schedules, {prefix_checks} injection bounds,"
          f" {completions} sorted completions")


def nested_prefix_trials():
    """Enumerate midpoint forests, measuring distance to an isotonic profile."""
    @lru_cache(None)
    def forests(n):
        if n == 0:
            return [((), 0, 0)]
        ans = [((0,)+g, depth, mass) for g, depth, mass in forests(n-1)]
        for width in range(2, n+1, 2):
            for g, depth, mass in maximal(width):
                ans.extend((g+h, max(depth, d), mass+a) for h, d, a in forests(n-width))
        return ans

    @lru_cache(None)
    def maximal(n):
        ans = []
        for (a, i, u), (b, j, v), left in product(forests(n//2), forests(n//2), (0, 1)):
            g = tuple(z+left for z in a)+tuple(z-1+left for z in b)
            ans.append((g, 1+max(i, j), n+u+v))
        return ans

    total = sharp = 0
    for n in range(2, 13, 2):
        for g, depth, mass in maximal(n):
            # After subtracting the constant real unused count, minimize
            # L1 distance over nondecreasing integer vectors. Clipping to
            # [min G,max G] cannot hurt.
            vals = range(min(g), max(g)+1)
            row = [0]*len(vals)
            for x in g:
                row = [base+abs(x-y) for base, y in zip(accumulate(row, min), vals)]
            lower = min(row)
            assert n <= lower*(1 << depth) and mass <= n*depth
            sharp += (n == lower*(1 << depth))
            total += 1
    assert sharp
    print(f"Nested midpoint prefix bound: {total} maximal-gap profiles with multiplicity,"
          f" {sharp} equalities in the isotonic estimate")


def loss_price_trials():
    """Compare affine envelopes when the second choice depends on the first."""
    R = 8
    count = centers = positive = 0

    def average(l, r):
        return tuple((x+y)/2 for x, y in zip(l, r))

    for s, t, s2, t2, root in product((-1, 1), repeat=5):
        def one(bit, side):
            return join(LEAF, LEAF, bit, lambda g: side)
        L = [one(i, s) for i in (0, 1)]
        J = [one(i, t) for i in (0, 1)]
        # Whichever extra comes second uses its conditional side.
        # Omitting a root is equivalent here to omitting its extra.
        together = [(one(a, s2 if b and rev else s), one(b, t2 if a and not rev else t))
                    for a, b, rev in product((0, 1), repeat=3)]
        P = [join(a, b, bit, lambda g: root) for (a, b), bit in product(together, (0, 1))]
        F, G = [lines(P, R, z) for z in (0, 1)]
        f, g, u, v = [lines(family, R, z) for family in (L, J) for z in (0, 1)]
        T = [average(lines([a], R, 0)[0], lines([b], R, 1)[0]) for a, b in together]
        F += [average(x, y) for x, y in product(f, u)]
        G += [average(x, y) for x, y in product(g, v)]
        groups = F, G, f, g, u, v, T
        grid = bends(sum(groups, []))

        def metrics(x):
            A, B, a, b, c, d, y = [top(h, x)[0] for h in groups]
            loss = (a+d)/2-y
            inc = A+B-(a+b+c+d)/2
            assert 2*A >= a+c and 2*B >= b+d and max(A, B) >= Q(1, 2)+y
            return a-b, c-d, a-b+c-d, loss, loss-Q(1, 2), inc, max(A-(a+c)/2, B-(b+d)/2)

        extra = set()
        for a, b in zip(grid, grid[1:]):
            for x, y in zip(metrics(a)[:5], metrics(b)[:5]):
                if x*y < 0:
                    extra.add(a+x*(b-a)/(x-y))
        grid = sorted(set(grid) | extra)
        values = [metrics(x) for x in grid]
        peak = max(row[6] for row in values)
        X = max(max(Q(0), row[3]) for row in values if row[2] == 0)
        for row in values:
            if row[2] == 0:
                assert Q(1, 2) <= peak+(row[1]-row[0])/4+X
        arclen = Y = Q(0)
        for a, b, r, z in zip(grid, grid[1:], values, values[1:]):
            if r[0]+z[0] >= 0 > r[1]+z[1]:
                arclen += b-a
                val = [min(Q(1, 2), max(Q(0), q[3])) for q in (r, z)]
                Y += (b-a)*sum(val)/2
        p, q, *children = [potential(grid, curve(h, grid), R) for h in groups[:6]]
        e = p+q-sum(children)/2
        assert arclen <= 2*integral(grid, [r[5] for r in values])+2*Y <= 2*e+2*Y
        assert peak**3 <= 64*R*e**2
        count += 1
        centers += X > 0
        positive += Y > 0
    assert positive and centers
    assert 2*128*48 <= (4*28)**2
    print(f"Loss at prices: {count} policies, {centers} positive crossing losses,"
          f" {positive} positive sign-set integrals")


def isotonic_l1(g):
    """Distance to an integer nondecreasing sequence, without using pooling."""
    if not g:
        return 0
    values = range(min(g), max(g)+1)
    row = [0]*len(values)
    for x in g:
        row = [cost+abs(x-y) for cost, y in zip(accumulate(row, min), values)]
    return min(row)


@lru_cache(None)
def pool_fit(bits):
    pools = []
    for value in bits:
        pools.append((value, 1))
        while len(pools) >= 2:
            x, a = pools[-2]
            y, b = pools[-1]
            if x*b < y*a:
                break
            pools[-2:] = [(x+y, a+b)]
    return tuple(q for x, a in pools for q in [Q(x, a)]*a)


def pool_trials():
    """Layer projections, actual reversed walks and the cost of the exceptions."""
    from itertools import combinations
    for n in range(1, 9):
        for bits in product(range(2), repeat=n):
            prefixes = list(accumulate(bits, initial=0))
            # Independent max-min formula, with all contiguous means.
            means = {(a, b): Q(prefixes[b]-prefixes[a], b-a)
                     for a, b in combinations(range(n+1), 2)}
            fit = tuple(max(min(means[a, b] for b in range(x+1, n+1))
                            for a in range(x+1)) for x in range(n))
            assert fit == pool_fit(bits)

    def shifted(seq, d):
        return tuple((a+d, b+d, s, special) for a, b, s, special in seq)

    def at_gap(g, m):
        half = len(g)//2
        j = len(g).bit_length()-1
        t = Q(1, 4)+Q((j-1) % m, 2*m)
        f = pool_fit(tuple(int(x+(i < half) >= 1) for i, x in enumerate(g)))
        return t, f

    def combine(left, right, m, override):
        x, l = left
        y, r = right
        n = len(x)
        events = l+shifted(r, n)
        if override:
            assert all(e[3] for e in events)
            side = override
        else:
            t, f = at_gap(x+y, m)
            side = 1 if f[n-1] <= t else -1
        g = tuple(v+(side == 1) for v in x)+tuple(v-(side == -1) for v in y)
        return g, events+((0, 2*n, side, bool(override)),)

    @lru_cache(None)
    def forests(n, m):
        if n == 0:
            return (((), ()),)
        ans = [((0,)+g, shifted(path, 1)) for g, path in forests(n-1, m)]
        for w in range(2, n+1, 2):
            for x, y in product(forests(w//2, m), repeat=2):
                for s in ((-1, 0, 1) if all(v[3] for v in x[1]+y[1]) else (0,)):
                    g, steps = combine(x, y, m, s)
                    for h, more in forests(n-w, m):
                        ans.append((g+h, steps+shifted(more, w)))
        return tuple(ans)

    tests = exceptional = ordinary = missed = paired = 0

    def inspect(g, seq, m):
        nonlocal tests, exceptional, ordinary, missed, paired
        n = len(g)
        H = n.bit_length()-1
        cycles = (H+m-1)//m
        C = 16*cycles+32*m*(m-1)
        act = sp = 0
        back = [0]*n
        special = [0]*n
        layers = {}
        for a, b, s, flag in reversed(seq):
            mid = (a+b)//2
            assert len(set(back[a:b])) == 1
            k = back[a]+(s == 1)
            bits = tuple(int(x >= k) for x in g[a:b])
            f = pool_fit(bits)
            j = (b-a).bit_length()-1
            cycle = (j-1)//m
            t = Q(1, 4)+Q((j-1) % m, 2*m)
            rng = range(a, mid) if s == 1 else range(mid, b)
            if not flag:
                assert (s == 1) == (f[mid-a-1] <= t)
            for i in rng:
                if flag:
                    special[i] += s
                    exceptional += 1
                else:
                    assert not special[i]
                    assert (s == 1) == (f[i-a] <= t)
                    layers.setdefault((i, k), []).append((s, cycle, t, f[i-a]))
                    ordinary += 1
                back[i] += s
            act += mid-a
            sp += flag*(mid-a)
        assert tuple(back) == g
        q = [0]*n
        paid = [0]*n
        V = Q(0)
        for k in {k for i, k in layers}:
            data = tuple(int(x >= k) for x in g)
            v = sum((p-x)**2 for p, x in zip(pool_fit(data), data))
            V += v
            seen = 0
            down = [0]*(m-1)
            for i, x in enumerate(data):
                ev = layers.get((i, k), [])
                if not ev:
                    continue
                assert all(l[0] == -r[0] for l, r in zip(ev, ev[1:]))
                if not any((s > 0) == bool(x) for s, *_ in ev):
                    assert len(ev) == 1
                    q[i] += 1
                    missed += 1
                    continue
                seen += 1
                paid[i] += len(ev)
                crossings = 0
                for (s, c, t, f), (u, d, y, h) in zip(ev, ev[1:]):
                    if c == d and s < 0:
                        assert h <= y < t < f and u == 1
                        idx = int((y-Q(1, 4))*2*m)
                        assert 0 <= idx < m-1
                        down[idx] += 1
                        crossings += 1
                        paired += 1
                assert len(ev) <= 2*cycles+2*crossings
            assert seen <= 8*v and all(cnt <= 16*m*v for cnt in down)
        D = isotonic_l1(g)
        assert V <= D and sum(paid) <= C*V
        for x, y, u, v in zip(g, special, paid, q):
            assert 2*v <= abs(x-y)+abs(y)-abs(x)
            assert u+v+abs(x) <= 2*u+abs(y)
        assert act-sp == sum(paid)+sum(q)
        budget = sp+sum(map(abs, special))
        assert act <= budget+C*D and act+sum(map(abs, g)) <= budget+2*C*D
        tests += 1

    for m in (1, 2, 3, 4):
        for g, seq in forests(8, m):
            inspect(g, seq, m)
        # Deeper examples, including several price cycles.
        for pattern in range(9):
            level = [((0,), ()) for _ in range(128)]
            for h in range(1, 8):
                nxt = []
                for i, (x, y) in enumerate(zip(level[::2], level[1::2])):
                    if (i+pattern*h) % 7 == 3:
                        nxt.append((x[0]+y[0], x[1]+shifted(y[1], len(x[0]))))
                    else:
                        side = (1 if (i+pattern) % 2 else -1) if h <= pattern % 4 else 0
                        nxt.append(combine(x, y, m, side))
                level = nxt
            inspect(*level[0], m)
    assert missed and exceptional and ordinary and paired
    print(f"Pool accounting: 510 binary fits, {tests} forests, {ordinary} ordinary and"
          f" {exceptional} prescribed crossings, {missed} unwitnessed, {paired} paired")


def opening_trials():
    """Decode openings after earlier work and check every proposed override."""
    trials = prefixes = completions = 0
    for r, j in ((4, 8), (4, 9), (8, 12)):
        w = 1 << j
        copies = 4*j+4
        a, b = 9, 9+w
        # The earlier history has one nonzero gap and extra exhaustions.
        earlier = [1, 3, 2, 4, 5, 6, 7, 8]
        for mode in range(4):
            def schedule(x, y, k, side):
                if k:
                    mid = (x+y)//2
                    if mode != 2:
                        yield from schedule(x, mid, k-1, -1)
                    if mode != 3:
                        yield from schedule(mid, y, k-1, 1)
                    yield x, y, side
            levels = r if mode < 2 else r.bit_length()-2
            sign = (-1, 1, 1, -1)[mode]
            planned = list(schedule(a, b, levels, sign))
            mids = {(x+y)//2 for x, y, s in planned}
            header = [a+1, b-1, a+2+mode]
            order = earlier+header
            order += [i for i in range(a+1, b) if i not in header and i not in mids]
            order += [(x+y)//2 for x, y, s in planned]
            starts = [i for i, (x, y) in enumerate(zip(order, order[1:]))
                      if y-x+2 >= 1 << (r+4) and not (y-x+2) & (y-x+1)]
            assert starts[-1] == len(earlier)
            x, y, z = order[starts[-1]:starts[-1]+3]
            assert (x-1, y+1, z-x-1) == (a, b, mode)
            supply = [copies]*(b+1)
            free, req = supply.copy(), [0]*(b+1)
            # A deliberately different virtual policy consumes from the right.
            online = virtual = 0
            virtual_free = supply.copy()
            cursor = b
            def issue(i, count):
                nonlocal virtual, cursor
                req[i] += count
                while count:
                    while not virtual_free[cursor]:
                        cursor -= 1
                    use = min(count, virtual_free[cursor])
                    virtual_free[cursor] -= use
                    count -= use
                    virtual += use*abs(cursor-i)

            gaps = {}
            extras = {(x+y)//2: (x, y, s) for x, y, s in planned}
            extras[1] = (0, 2, -1)
            for site in order:
                assert free[site]
                issue(site, free[site])
                free[site] = 0
                if site not in extras:
                    continue
                x, y, side = extras[site]
                assert min(free[x], free[y]) >= 2 and not any(free[x+1:y])
                issue(site, 1)
                free[x if side == 1 else y] -= 1
                online += (y-x)//2
                # Check the stated bounds with the actual signed profiles.
                g = list(accumulate(c-f-d for c, f, d in zip(supply, free, req)))
                gaps = {(l, h): d for (l, h), d in gaps.items() if h <= x or l >= y}
                gaps[x, y] = isotonic_l1(g[x:y])
                D = sum(gaps.values())
                l1 = sum(map(abs, g))
                Qpool = sum(map(abs, accumulate(h-f for h, f in zip(virtual_free, free))))
                assert online+Qpool-virtual <= online+l1 <= (r+1)*D
                assert D <= 1+w//2
                if x >= a:
                    assert online-1 <= r*w//2  # cell charge, excluding the ordinary step
                    assert online-1 + l1-1 <= (r+1)*(D-1)
                    prefixes += 1
            assert len(mids) == len(planned) and not any(free[a+1:b])
            v = g[a:b]
            if mode < 2:
                assert online-1 == r*w//2
                assert all(2*sum(abs(i-mode+t) for i in v) == w for t in (0, 1))
            else:
                assert online-1 == w-2*w//r and D-1 == 2*w//r
                assert sum(abs(i-sign) for i in v) == 2*w//r
            for shift in (-1, 0, 1):
                final = [i+h for i, h in zip(req, free)]
                final[a] -= shift
                final[b] += shift
                assert min(final) >= 0 and sum(final) == sum(supply)
                opt = sum(abs(i//copies-y) for i, y in enumerate(expand(final)))
                assert opt == 1+sum(abs(x+shift) for x in v)
                completions += 1
            trials += 1
    print(f"Opening codes: {trials} replays, {prefixes} proposed admissions,"
          f" {completions} sorted completions")


def simultaneous_trials():
    """Test both price ranges and the loss bounds by exact arithmetic."""
    params = scores = pairs = cell_checks = 0
    for C in (Q(1), Q(3, 2), Q(5), Q(31), Q(100), Q(511)):
        u = 1
        while 1 << u < 32*(C+1):
            u += 1
        r = 1 << u
        for s in (1, 2, 4, 7):
            B = 1 << s
            p = B*(u+1)
            residual = Q(B-1, B)**p
            assert 2*r*residual <= 1
            log_L = r+4+p*s
            assert log_L-p*s == r+4
            # Widths in units of L. A partial cell can never be counted
            # as available when establishing the separate lower bound.
            Z = 64*r
            for count, offset in product((8*r, 16*r), (0, 1, Z//2, Z-1)):
                W = count*Z
                cells_met = (W+offset+Z-1)//Z
                assert cells_met <= count+2
                assert Q(cells_met*r, W)+Q(1, 32) <= Q(1, 16)
                for start in (offset, offset+W//2):
                    whole = (start+W//2)//Z - (start+Z-1)//Z
                    covered = Q(whole*Z, W//2)*(1-residual)
                    assert covered >= 1-Q(1, r)
                    cell_checks += 1
            for R in (C, C+r+1, 4*(C+r+1)):
                for E in (Q(0), Q(1, 16)):
                    for theta in sorted({Q(0), C, Q(r, 2), R}):
                        if theta > R:
                            continue
                        T = ((C-theta)/2+E if theta <= C
                             else E-(theta-C)*(Q(1, 2)-E)/(C+1))
                        middle = (r-1-theta)/2
                        tail = -theta*Q(3, 2*r)
                        if theta <= r//2:
                            assert middle-T >= r//8
                        if theta >= r//2:
                            assert tail-T >= theta/(4*(C+1))
                        if not theta:
                            assert middle-T >= (r-1-C)/2-Q(1, 16)
                        params += 1

    # All pairs of height-two midpoint plays, all sides and omissions.
    # Use the least C on this finite menu covering the prefix comparisons.
    def choices(h):
        if not h:
            return [LEAF]
        ns = choices(h-1)
        return [join(l, r, bool(s), lambda _: s)
                for l, r, s in product(ns, ns, (-1, 0, 1))]
    ns = choices(2)
    C = max(Q(n.cost, min(sum(abs(x+i) for x in n.profile) for i in (-1, 0, 1)))
            for n in ns if n.cost)
    R = 4*C+1
    for x, y in product(ns, repeat=2):
        cost = Q(x.cost+y.cost, 8)
        e0, e1 = [Q(sum(abs(u+j-z) for z, n in enumerate((x, y))
                          for u in n.profile), 8) for j in (0, 1)]
        assert cost <= C*min(e0, e1)
        for t in (Q(0), Q(1, 4), (1-C/R)/2, Q(1, 2), (1+C/R)/2, Q(3, 4), Q(1)):
            score = cost-R*((1-t)*e0+t*e1)
            c = -R*min(t, 1-t)
            theta = R*abs(1-2*t)
            e = e0 if t <= Q(1, 2) else e1
            assert cost >= Q(1, 2)-e
            assert score == c+cost-theta*e-(R-theta)*(e0+e1-1)/2
            upper = (C-theta)/2 if theta <= C else (C-theta)/(2*(C+1))
            assert score <= c+upper
            scores += 1
        pairs += 1
    print(f"Simultaneous losses: {params} parameter checks, {cell_checks} half windows,"
          f" {pairs} pairs,"
          f" {scores} price bounds")


# Deterministic grid rule, Sections 2-5 of the paper.
@lru_cache(None)
def cubic(p):
    return p*p*(3-2*p)


@lru_cache(None)
def rounding_stats(row):
    weights = [cubic(p) for p in row]
    return sum(weights)-len(row)//2, 1+sum(z*(1-z) for z in weights)


@lru_cache(None)
def grid_breakpoints(f, m, n):
    # Y >= i on the shortest minimizing suffix for cost 1{F<i} - theta.
    # Threshold for entering this suffix equals one minus the monotone
    # fit of 1{F>=i}. Also check against the primal below.
    levels = {i: pool_fit(tuple(int(v >= i) for v in f)) for i in range(1, m+1)}
    def threshold(x, i):
        if i <= 0:
            return Q(0)
        if i > m:
            return Q(1)
        return 1-levels[i][x]
    # k = -n+1,...,n. At interior prices q>=k iff price<=threshold.
    return tuple(tuple(threshold(x, f[x]-k+1) for k in range(1-n, n+1))
                 for x in range(len(f)))


@lru_cache(None)
def check_grid_primal(f, m, n):
    from itertools import combinations_with_replacement
    menus = grid_breakpoints(f, m, n)
    breaks = sorted(set(sum(menus, ())) | {Q(0), Q(1)})
    feasible = [tuple(t-i for t, i in zip(f, y))
                for y in combinations_with_replacement(range(m+1), len(f))]
    lines_q = [(sum(max(-x, 0) for x in q), sum(q), q) for q in feasible]
    tests = 0
    for t in breaks[1:-1]+[(a+b)/2 for a, b in zip(breaks, breaks[1:])]:
        vals = [(a+t*b, q) for a, b, q in lines_q]
        best = min(vals)[0]
        true = tuple(map(max, zip(*(q for c, q in vals if c == best))))
        got = tuple(sum(t <= p for p in row)-n for row in menus)
        assert got == true and true in feasible
        tests += 1
    return tests


@lru_cache(None)
def epoch_tent(a, d):
    return max(Q(0), min(Q(1), 2*d/a-1, 2-d/(2*a)))


def vote_batch(state, width, amount, target):
    bit, count = state
    assert 0 <= count < width and 0 < amount <= width and bit != target
    return (target, 0) if count+amount >= width else (bit, count+amount)


@lru_cache(None)
def grid_parameters(M):
    H = 16
    while 9**H <= M*8**H:
        H *= 4
    B = 1
    while (2*B*(H.bit_length()-1))**2 <= H:
        B *= 2
    P = 2**120*H**16
    return H, B, P, tuple(1 << i for i in range(B.bit_length()))


@lru_cache(None)
def window_width(P, power):
    R = -(-9**power // 8**power)
    return P*P*R


@lru_cache(None)
def grid_windows(M, gap, x):
    H, B, P, modes = grid_parameters(M)
    j = 0
    while 9**(j+1) <= gap*8**(j+1):
        j += 1
    assert j < H
    keys = []
    for a in modes:
        span = B//a
        phase = j//span
        power = (phase+1)*span
        W = window_width(P, power)
        i, off = divmod(x, W)
        psi = min(Q(1), Q(P*(1+2*min(off, W-1-off)), 2*W))
        keys.append(((a, phase, i), W, psi))
    return j, keys


def observed_windows(M, requests, path):
    """Count distinct (mode, epoch, window) observations after a replay."""
    H, B, P, modes = grid_parameters(M)
    # U_0 = P W >= P^3. Sort the remaining segments by left endpoint.
    segments = sorted((min(r, y), max(r, y)) for r, y in zip(requests, path)
                      if abs(r-y) >= P**3)
    if not segments:
        return 0
    longest = max(hi-lo for lo, hi in segments)
    total = 0
    for a in modes:
        span = B//a
        for power in range(span, H+1, span):
            W = window_width(P, power)
            if longest < P*W:
                break  # Widths are nondecreasing within a mode.
            # Count the union of wholly covered window indices [first, stop)
            # without listing the individual windows of a long segment.
            end = 0
            for lo, hi in segments:
                if hi-lo < P*W:
                    continue
                first, stop = (lo+W-1)//W, hi//W
                total += max(0, stop-max(first, end))
                end = max(end, stop)
    return total


class GridStats(NamedTuple):
    cost: int
    optimum: int
    long_steps: int
    marks: int
    hits: int
    votes: int
    toggles: int
    observations: int


@lru_cache(None)
def shifted_lengths(row, h):
    return tuple(max(Q(0), min(Q(1), 2*(v-Q(1, 4)-h))) for v in row)


def grid_replay(servers, requests, M, seed_bits=0):
    # A positive mask prescribes initial bits and forces the spatial factor
    # to one. It does not change the window widths or counter thresholds.
    n = len(servers)
    assert n == len(requests)
    H, B, P, modes = grid_parameters(M)
    delta, sigma = Q(1, 2**20*B), Q(1, 256)
    qzero = (Q(1),)*n+(Q(0),)*n
    mark = [qzero]*M
    prev = [qzero]*M
    prev_stats = [rounding_stats(qzero)]*M
    guard, bounds = [[0, 0] for _ in range(M)], [[0, 0] for _ in range(M)]
    guard_tv = [0, 0]
    total_marker = movement = Q(0)
    f = [sum(y <= x for y in servers) for x in range(M)]
    free = list(servers)
    g = [0]*M
    A = along = marked = longmarked = exterior = hits = voted = longsteps = toggles = 0
    fields = {}
    recorded = set()
    tracks = {}
    memo = {}
    groups = {}
    path = []
    def blend(x, gap, d):
        key = (x, gap, d)
        if key in memo:
            return memo[key]
        opts = []
        for addr, length, psi in grid_windows(M, gap, x)[1]:
            a = addr[0]
            if seed_bits:
                psi = Q(1)
            bit = fields.get(addr, (bool(seed_bits & a), 0))[0]
            opts.append((bit*psi*epoch_tent(a, d), addr, length, psi))
        peak, addr, length, psi = max(opts)
        memo[key] = (peak/4-Q(1, 8), addr, length)
        return memo[key]

    for step, r in enumerate(requests, 1):
        memo.clear()
        m = n-step
        f = [v-(x >= r) for x, v in enumerate(f)]
        tvals = grid_breakpoints(tuple(f), m, n)
        if n <= 3:
            check_grid_primal(tuple(f), m, n)
        stats = []
        for x, row in enumerate(tvals):
            lo, p, hi = (shifted_lengths(row, h) for h in (-delta, Q(0), delta))
            z = tuple(max(a, min(b, v)) for a, b, v in zip(hi, lo, mark[x]))
            movement += sum(abs(cubic(u)-cubic(v)) for u, v in zip(z, mark[x]))
            total_marker += sum(abs(u-v) for u, v in zip(z, mark[x]))
            mark[x] = z
            for i, (l, h) in enumerate(((Q(1, 16), Q(1, 8)), (Q(7, 8), Q(15, 16)))):
                lq, hq = (sum(a <= v for v in row)-n for a in (l, h))
                w = max(hq, min(guard[x][i], lq))
                guard_tv[i] += abs(w-guard[x][i])
                guard[x][i] = w
                bounds[x] = [min(w, bounds[x][0]), max(w, bounds[x][1])]
            data = list(map(rounding_stats, (lo, p, hi, z)))
            spread = bounds[x][1]-bounds[x][0]
            assert 0 <= data[0][0]-data[2][0] <= 8*delta*spread
            assert data[0][0] >= data[3][0] >= data[2][0]
            old_s, old_d = prev_stats[x]
            new_s, new_d = data[1]
            E = sum((u-v)**2 for u, v in zip(p, prev[x]))
            assert max(0, abs(new_s-old_s)-3*E, abs(new_d-old_d)-3*E)**2 <= 36*old_d*E
            assert new_d <= 1+Q(spread, 4)
            prev[x], prev_stats[x] = p, data[1]
            if x:
                for idx in range(3):
                    s0, d0 = stats[-1][idx]
                    s1, d1 = data[idx]
                    assert f[x]-s1-(f[x-1]-s0) >= abs(d1-d0)
            stats.append(data)

        inside = min(free) < r < max(free) and r not in free
        u = sum(y <= r for y in free)
        if inside:
            left = max(y for y in free if y < r)
            right = min(y for y in free if y > r)
            gap = right-left
            def Z(x, idx):
                s, d = stats[x][idx]
                return f[x]-s+blend(x, gap, d)[0]
            L = Z(r-1, 2) <= u-Q(1, 2)-sigma
            R = Z(r, 0) >= u-Q(1, 2)+sigma
            take_left = L if L != R else r-left <= right-r
            server = left if take_left else right
        else:
            server = min(free, key=lambda y: abs(y-r))
        free.remove(server)
        path.append(server)
        cost = abs(server-r)
        A += cost
        long = inside and 2*cost > gap
        along += long*cost
        longsteps += long
        exterior += (not inside)*cost
        votes = {}
        for x in range(min(server, r), max(server, r)):
            old = g[x]
            sign = 1 if server < r else -1
            g[x] += sign
            k = max(old, g[x])
            assert k == f[x]-u+1 and bounds[x][0] < k <= bounds[x][1]
            if not inside:
                continue
            j, keys = grid_windows(M, gap, x)
            half = k-Q(1, 2)
            s, d = stats[x][1]
            b, addr, W = blend(x, gap, d)
            marker_s, marker_d = stats[x][3]
            c = marker_s-blend(x, gap, marker_d)[0]
            v = bounds[x][1]-bounds[x][0]
            assert sign*(c-half) >= (Q(1, 512) if long else -Q(1, 128)-16*delta*v)
            assert abs(s-b-c) <= 12*delta*v
            tracks.setdefault(x, []).append((j, c))
            onmark = min(abs(server-x), abs(server-x-1))*4 < cost
            groups.setdefault((x, j, k), []).append((onmark, long, sign))
            marked += onmark
            longmarked += onmark and long
            if not onmark or (x, j) in recorded or abs(s-b-half) > Q(1, 64):
                continue
            hits += 1
            recorded.add((x, j))
            if b <= 0:
                key = next((item for item in keys if item[0][0] <= d < 2*item[0][0]), None)
                if key is None or (key[2] < 1 and not seed_bits):
                    continue
                addr, W, _ = key
            target = b <= 0
            assert Q(addr[0], 2) <= d <= 4*addr[0]
            votes[addr, W, target] = 1+votes.get((addr, W, target), 0)
            voted += 1
        for (addr, W, target), amount in votes.items():
            before = fields.get(addr, (bool(seed_bits & addr[0]), 0))
            fields[addr] = vote_batch(before, W, amount, target)
            toggles += fields[addr][0] != before[0]
        assert g == [v-sum(y <= x for y in free) for x, v in enumerate(f)]

    opt = sum(abs(u-v) for u, v in zip(sorted(servers), sorted(requests)))
    assert A >= opt == sum(map(abs, g)) and sorted(path) == sorted(servers)
    assert max(guard_tv) <= 33*opt and total_marker <= (1+1/delta)*opt
    assert movement <= 2*total_marker
    V = sum(abs(b-a) for hist in tracks.values()
            for (_, a), (_, b) in zip(hist, hist[1:]))
    assert all(all(i <= j for (i, _), (j, _) in zip(hist, hist[1:]))
               for hist in tracks.values())
    distinct = 0
    for history in groups.values():
        distinct += any(marked_here for marked_here, _, _ in history)
        for tagged, _, direction in history:
            if tagged:
                assert all(long for _, long, e in history if e != direction)
    assert along <= 4*longmarked and longmarked <= distinct+512*V
    assert A-exterior <= 4*marked and marked <= distinct+along
    assert exterior <= sum(b-a for a, b in bounds)
    assert toggles <= voted <= hits
    return tuple(path), GridStats(A, opt, longsteps, marked, hits, voted, toggles,
                                  observed_windows(M, requests, path))


def rounding_trials():
    from itertools import combinations_with_replacement
    from random import Random
    runs = variant = changes = 0
    check_grid_primal.cache_clear()
    ordinary, prescribed = Counter(), Counter()
    def test(servers, requests, M, variants=False):
        nonlocal runs, variant, changes
        assert grid_parameters(M)[1] == 1  # All small-grid inputs have B = 1.
        ans, totals = grid_replay(servers, requests, M)
        runs += 1
        ordinary.update(totals._asdict())
        if variants:
            for seed in (1, 2, 3):
                alt, stats = grid_replay(servers, requests, M, seed)
                prescribed.update(stats._asdict())
                variant += 1
                changes += ans != alt

    for n in (1, 2, 3):
        for servers in combinations_with_replacement(range(4), n):
            for requests in product(range(4), repeat=n):
                test(servers, requests, 3)
    first_block = check_grid_primal.cache_info().currsize
    rng = Random(30806)
    for i in range(80):
        n = rng.randrange(4, 9)
        M = rng.choice((5, 7, 12, 18))
        servers = tuple(rng.randrange(M+1) for _ in range(n))
        requests = tuple(rng.randrange(M+1) for _ in range(n))
        test(servers, requests, M, i < 10)
    for gap in range(2, 26):
        for r in range(1, gap):
            test((0, gap), (r, r), gap, gap <= 6)
    test((0, 0, 8, 8), (4, 5, 4, 7), 8, True)
    all_states = check_grid_primal.cache_info().currsize
    assert 0 < first_block < all_states
    assert changes > 0 and ordinary['long_steps'] > 0 and ordinary['hits'] > 0
    print(f"Distinct primal states: {first_block} after the four-site block,"
          f" {all_states} across the full grid suite")
    for label, counts in ((f"Ordinary grids: {runs} runs", ordinary),
                          (f"Prescribed states: {variant} runs, {changes} changed paths", prescribed)):
        print(f"{label}, B=1, {counts['long_steps']} long steps, {counts['marks']} marks,"
              f" {counts['hits']} hits, {counts['votes']} votes, {counts['toggles']} toggles,"
              f" {counts['observations']} observed windows")


def rounding_account_trials():
    # Check the mesh-charging logic on all four-time trajectories of
    # a single threshold (including endpoints and ties).
    from itertools import combinations
    grid = tuple(Q(i, 8) for i in range(9))
    intervals = list(combinations(range(4), 2))
    trajectories = bands = 0
    for row in product(grid, repeat=4):
        charges = {}
        for i, j in intervals:
            low, high = min(row[i:j+1]), max(row[i:j+1])
            if low == high:
                continue
            count = 2
            while count*(high-low) <= 2:
                count *= 2
            assert (high-low)*count <= 4
            idx = int(low*count)+1
            a, b = Q(idx, count), Q(idx+1, count)
            assert low < a < b < high
            def clip_marker(prev, value):
                return max(int(value >= b), min(int(value >= a), prev))
            for initial in (0, 1):
                trace = list(accumulate(row, clip_marker, initial=initial))[1:]
                assert min(trace[i:j+1]) == 0 and max(trace[i:j+1]) == 1
            charges[i, j] = (a, b)
            bands += 1
        if charges.get((0, 1)) == charges.get((1, 3)) and (0, 1) in charges:
            a, b = charges[0, 1]
            trace = list(accumulate(row, clip_marker, initial=0))[1:]
            assert sum(abs(y-x) for x, y in zip(trace, trace[1:])) >= 2
        trajectories += 1
    # Verify the on/off batch comparison under arbitrary bad votes.
    samples = 0
    for W in (1, 2, 3, 4):
        for sizes in product(range(1, W+1), repeat=6):
            for good in (False, True):
                state = False, 0
                good_count = bad = toggles = 0
                for size in sizes:
                    target = not state[0]
                    good_count += size*(good == target)
                    bad += size*(good != target)
                    state = vote_batch(state, W, size, target)
                    toggles += state[0] == target
                    assert W*toggles <= good_count+bad
                    assert good_count <= 2*W+2*bad
                samples += 1

    params = 0
    for i in range(2, 13):
        H = 4**i
        B = 1
        while 2*B*(2*i) <= 2**i:
            B *= 2
        assert B*(2*i)**2 <= H//B <= 2*(2**i)*(2*i)
        P = 2**120*H**16
        # Find the common minimum separation by binary search.
        lo, hi = 0, 4096*(1+2*i)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if 9**mid < 16*P**3*8**mid:
                lo = mid
            else:
                hi = mid
        D = hi
        assert 9**D >= 16*P**3*8**D and 9**lo < 16*P**3*8**lo
        assert 6*2**34*H**2 < 2**60*H**8
        assert sum((H//B)*(1 << k) for k in range(B.bit_length())) < 2*H
        classes = 0
        for k in range(B.bit_length()):
            a = 1 << k
            J = 1+(D*a+B-1)//B
            assert (J-1)*(B//a) >= D
            classes += J
            d1, d2 = Q(a, 2), Q(4*a)
            assert epoch_tent(a, d1) == epoch_tent(a, d2) == 0
            for d in (Q(a), Q(2*a)):
                assert epoch_tent(a, d) == 1
                for e in (Q(3, 1000), -Q(3, 1000)):
                    assert epoch_tent(a, d+e)/4-Q(1, 8) > Q(1, 10)
            # Contract using d <= 4a at a hit.
            assert 12*Q(1, 2**20)+3*Q(1, 2**40*a) < Q(1, 1000)
            params += 1
        assert classes <= 2*B.bit_length()+2*D
    assert Q(1, 80)-Q(1, 128) > Q(1, 256)
    assert Q(1, 80)+Q(28, 2**20) < Q(1, 64)
    assert Q(2, 64)+Q(3, 1000) < Q(1, 20)
    assert 20*(2048+1)+16*512 < 2**18
    # Absolute constants in Section 9, using lambda >= 4 and B lambda^2 <= Q.
    assert 80*7+66 < 4*2**8
    assert 2*(1+2**20)+8*66 < 2**23
    mark_coeff = 20*2048+16*512
    assert 66+20*2**9+mark_coeff*2**23 < 2**40
    assert 20+mark_coeff < 2**18
    assert 9**6 > 2*8**6
    assert 2*(1+4)+2*(6*(364+48*4)+1) < 4*2**12
    assert 17*66+2**12*(2**23+66)+2**60 < 2**61
    assert 32*66 < 2**12
    assert 2*(2**40+2**18*(3*2**61+2**12)) < 2**84
    print(f"Oscillation: {trajectories} threshold paths, {bands} mesh charges,"
          f" {params} width and scale checks")
    print(f"Abstract counter batches: {samples} six-update histories,"
          " thresholds 1 to 4, common good direction assumed")


def observation_trials():
    # Abstract observation schedules. A time point is a hit, labeled
    # by its epoch. The construction allows split and terminal epochs.
    from itertools import combinations_with_replacement
    trials = skips = split = 0
    for epochs in combinations_with_replacement(range(4), 7):
        present = sorted(set(epochs))
        after = {i: len(epochs)-epochs[::-1].index(i) for i in present}
        # Observation just after a time slot, or absent. Include all orders.
        for ends in product(*(list(range(after[i], 8))+[None] for i in present)):
            T = dict(zip(present, ends))
            used = set()
            start = 0
            while start < 7:
                i = epochs[start]
                assert i not in used
                used.add(i)
                split += bool(start and epochs[start-1] == i)
                stop = T[i] if T[i] is not None else 7
                assert start < after[i] <= stop
                assert all(k == i for k in epochs[start:after[i]])
                assert all(k > i for k in epochs[after[i]:stop])
                skips += stop-after[i]
                start = stop
            assert start == 7
            trials += 1
    assert skips and split

    # Edge geometry in both directions. Enumerate every pair of gaps
    # nested about the edge [0,1] through length 23.
    pairs = margins = 0
    for L, R in product(range(23), range(1, 24)):
        if L+R > 23:
            continue
        for l, r in product(range(L+1), range(1, R+1)):
            for a, b, c, d in ((l, r, L, R), (L, R, l, r)):
                # Up crossing of first gap and down crossing of second.
                assert (a+1)+d >= min(a+b, c+d)
                if 8*max(a+b, c+d) <= 9*min(a+b, c+d):
                    if 4*a < a+b:
                        assert 2*d > c+d
                        margins += 1
                    if 4*(b-1) < a+b:
                        assert 2*(c+1) > c+d
                        margins += 1
                pairs += 1
    print(f"Abstract observation schedules: {trials} schedules, {skips} skipped hits,"
          f" {split} split epochs")
    print(f"Crossing geometry: {pairs} nested ordered gap pairs, {margins} forced long crossings")


def real_budget_trials():
    from itertools import combinations
    # Use a simple deterministic virtual nearest rule to test the conversion
    # separately from the grid guarantee. Track its actual prefix cost.
    runs = replays = collisions = 0
    for servers in ((Q(-3), Q(1, 2), Q(9)), (0, 0, 1), (0, 2, 3)):
        n = len(servers)
        for demands in product((-4, 0, Q(1, 2), 1, 3, 9), repeat=n):
            def dist(left, right):
                assert len(left) == len(right)
                return sum(abs(servers[i]-servers[j]) for i, j in zip(sorted(left), sorted(right)))

            def inject(req, sup):
                return min(sum(abs(x-y) for x, y in zip(sorted(req), ss))
                           for ss in combinations(sorted(sup), len(req)))

            real = list(range(n))
            virt = list(real)
            budget = total = actual = virtual = potential_now = 0
            spent = 0
            for t, req in enumerate(demands, 1):
                optimum = inject(demands[:t], servers)
                if optimum > budget:
                    replays += 1
                    budget = max(2*budget, optimum)
                    total += budget
                    assert total <= 4*optimum
                    groups = []
                    for i, y in enumerate(servers):
                        if not i or y-servers[i-1] > 2*budget:
                            groups.append([])
                        groups[-1].append(i)
                    origins = [servers[g[0]]-budget for g in groups]
                    unit = Q(budget, n)
                    def locate(x):
                        return next(j for j, g in enumerate(groups)
                                    if origins[j] <= x <= servers[g[-1]]+budget)
                    def rnd(x):
                        z = (x-origins[locate(x)])//unit
                        assert 0 <= z <= 2*n*n
                        return z
                    roundopt = 0
                    for j, g in enumerate(groups):
                        rs = [rnd(x) for x in demands[:t] if locate(x) == j]
                        ss = [rnd(servers[i]) for i in g]
                        assert len(rs) <= len(ss)
                        roundopt += inject(rs, ss)*unit
                    assert roundopt <= 3*budget
                    def choose(x):
                        g = groups[locate(x)]
                        return min((i for i in virt if i in g),
                                   key=lambda i: (abs(rnd(x)-rnd(servers[i])), i))
                    old = virt
                    oldcost = virtual
                    virt = list(range(n))
                    virtual = 0
                    for x in demands[:t-1]:
                        i = choose(x)
                        virt.remove(i)
                        virtual += abs(x-servers[i])
                    assert dist(old, virt) <= oldcost+virtual
                    assert dist(real, virt) <= potential_now+dist(old, virt)
                    spent += oldcost+virtual
                    potential_now = dist(real, virt)
                idx = choose(req) if budget else next(i for i in virt if servers[i] == req)
                y = real[virt.index(idx)]
                real.remove(y)
                virt.remove(idx)
                collisions += y != idx
                before = potential_now
                potential_now = dist(real, virt)
                inc = abs(req-servers[idx])
                assert abs(req-servers[y])+potential_now <= inc+before
                virtual += inc
                actual += abs(req-servers[y])
                spent += inc
                assert actual+potential_now <= spent
            runs += 1
    assert collisions
    print(f"Real-coordinate conversion: {runs} runs, {replays} phase starts,"
          f" {collisions} partner changes")


def auxiliary_trials():
    H = 3
    n = sizes(H)[-1]
    policy = lambda p: local308(p, n)
    runs = choices = 0
    for h in range(H+1):
        nodes = all_trees(h, policy)
        assert len(nodes) == 2**(2**h-1)
        for tree in nodes:
            for offset in range(0, 2**H, 2**h):
                choices += physical(tree, H, offset)
                runs += 1
    print(f"Full DP: {runs} physical runs, {choices} choices, {3*runs} completions")

    # Exhaustive join tests through four levels for fixed deterministic policies.
    H = 4
    n = sizes(H)[-1]
    policies = [lambda p: local308(p, n), lambda p: 1, lambda p: -1,
                lambda p: 1 if (sum(p)+p[0]+len(p).bit_length())%3 else -1]
    tests = 0
    for rule in policies:
        for l, r in product(all_trees(H-1, rule), repeat=2):
            a = join(l, r, False, rule)
            b = join(l, r, True, rule)
            for z in (0, 1):
                L = lines([l], 7, z)[0]
                M = lines([r], 7, z)[0]
                assert lines([a], 7, z)[0] == tuple((x+y)/2 for x, y in zip(L, M))
            s = lines([b], 7, int(b.side == 1))[0]
            u, v = lines([l], 7, 0)[0], lines([r], 7, 1)[0]
            assert s == ((1+u[0]+v[0])/2, (u[1]+v[1])/2)
            tests += 1
    print(f"Exact affine identities: {tests} ordered pairs, {len(policies)} policies")

    H, R = 10, 16
    n = sizes(H)[-1]
    for k, rule in enumerate(policies):
        family, passed = compact(H, R, rule)
        status = ("R exceeded at height "+str(passed+1)) if passed < H else "completed"
        print(f"Policy {k}: {passed} potential increases, {status}, best sampled ratio {witness_ratio(family)}")
    H = 7
    n = sizes(H)[-1]
    family, passed = compact(H, 16, lambda p: local308(p, n))
    assert passed == H
    extra = sum(physical(x, H, full_dp=False) for x in family)
    print(f"Full-grid suffix test: {len(family)} runs, {extra} choices, {3*len(family)} completions")

    cycling_tests()
    position_checks()
    outside_history()
    graph_trials()
    trim_trials()
    reset_trials()
    override_trials()
    coded_trials()
    error_trials()
    tent_trials()
    scale_trials()
    optimized_trials()
    forest_trials()
    representative_trials()
    parameter_trials()
    spatial_trials()
    packing_parameters()
    packing_curves()
    packing_loss_trials()
    nested_prefix_trials()
    loss_price_trials()
    pool_trials()
    opening_trials()
    simultaneous_trials()


def main():
    print("Auxiliary examples (excluded from the grid replay totals)")
    auxiliary_trials()
    print("Finite checks for the paper")
    rounding_trials()
    rounding_account_trials()
    observation_trials()
    real_budget_trials()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
