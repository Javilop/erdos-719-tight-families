#!/usr/bin/env python3
"""Independent finite checks for POINT-LINK-4zz7qr.md (Python 3.10+).
These tests do not assume any output of verify.py or enumerate families G.
"""
from fractions import Fraction as F
from itertools import combinations as choose, product
from math import comb


def require(test, label):
    if not test:
        raise ValueError(label)


def subsets(items, size):
    return [frozenset(x) for x in choose(sorted(items), size)]


def nonempty(items):
    for k in range(1, len(items)+1):
        yield from subsets(items, k)


def blocked(block, rows):
    return all(any(len((block - {e}) & row) >= 3 for row in rows) for e in block)


def chain_audit(drop_last=False):
    """Fix one crossing and a nonmutual chain through the same point.
    For every third owner, keep just one arbitrary exterior choice.
    The two choices of j may be stopped by the same block or different
    blocks. In the latter case the two supports must meet in at most two.
    """
    base = ['brs', 'bxy', 'buv']
    t = set('zbrx')
    ncase = tries = 0
    for extra in ('', 'u', 'v', 'w'):
        q = base + (['rx' + extra] if extra else [])
        pack = [set('z' + a) for a in q]
        require(all(len(a & b) <= 2 for a, b in choose(pack, 2)), 'packing')
        # All special points, a possible fresh tip e, five block fillers.
        letters = set('zbrsxyuv' + extra)
        tips = sorted((letters | {'e'}) - t - set(extra)) if extra else ['']
        for tip in tips:
            ncase += 1
            universe = letters | set(tip) | set('01234')
            blocks = [w for w in subsets(universe, 5)
                      if all(len(w & r) <= 2 for r in (pack[:2]+pack[3:] if drop_last else pack))]
            families = []
            for option in 'uv':
                ins = [t, set('brsy'), set('bxy' + option)]
                if extra:
                    ins.append(set('rx' + extra + tip))
                if any(len(a & b) >= 3 for a, b in choose(ins, 2)):
                    continue
                require(all(len(row & pack[2]) <= 2 for row in ins), 'retained row')
                tries += 1
                families.append([w for w in blocks if blocked(w, ins)])
            require(families, 'every choice clashes')
            require(not any(all(a == b or len(a & b) <= 2 for a, b in choose(ws, 2))
                            for ws in product(*families)), 'live nonmutual crossing')
    return ncase, tries


# W = A | B | {4}. Common tag 5, extra point 6 at the anchor, root 7.
A, B = frozenset((0, 1)), frozenset((2, 3))
W = A | B | {4}


def options(other_slot):
    for tips in nonempty(other_slot | {4}):
        if len(tips) == 1:
            yield 'S', tips
        elif 4 in tips:
            yield 'C', tips
        yield 'D', tips | {6}


def survives(x, y, b, a, anchor):
    t = {a, b, 5}
    q = (A | {5}, B | {5}, frozenset((a, b, 6)))
    opts = [h-t for h in (x, y, anchor)]
    if not all(opts):
        return False
    if any(opts[i] == q[j]-t and opts[j] == q[i]-t for i, j in choose(range(3), 2)):
        return False
    possible = False
    for selected in product(*opts):
        rows = [r | {s} for r, s in zip(q, selected)]
        if any(len(p & r) >= 3 for p, r in choose(rows, 2)):
            continue
        possible = True
        if not blocked(W, rows + [t | {7}]):
            return False
    return possible


def crossing_audit(bad_exposure=False):
    """Enumerate both slots simultaneously, not the charges separately."""
    counts = {}
    dc_schedules = 0
    for (kind, x), (other, y) in product(options(B), options(A)):
        key = kind + other
        if key not in ('CC', 'CS', 'SS', 'DC', 'DS'):
            continue
        counts[key] = counts.get(key, 0) + 1
        possible = {}
        for b, a in product(A, B):
            simple = [frozenset([d]) for d in W-{a, b}]
            anchors = [h for h in simple + [frozenset([4, 5])] if survives(x, y, b, a, h)]
            if anchors:
                possible[b, a] = anchors
        if key == 'CC':
            # Cover all but one endpoint on each side.
            for u, v in product(A & y, B & x):
                exposed = (u if bad_exposure else 1-u, 5-v)
                require(exposed not in possible, 'CC')
        if key == 'CS':
            for b in y & A or A:
                uncovered = [h for (i, j), hs in possible.items() if i == b for h in hs]
                require(not uncovered if 4 not in y else all(len(h) == 1 for h in uncovered), 'CS')
        if key == 'SS':
            count = int(4 in x)+int(4 in y)
            require(len(possible) <= 2*count, 'SS count')
            if count == 2:
                require(all(len(h) == 1 for hs in possible.values() for h in hs), 'SS anchor')
        if key in ('DC', 'DS'):
            # Anchors for distinct actual crossings share 6, hence their
            # slot edges must form a matching. Allow every such subcollection.
            for (b, a), hs in possible.items():
                require(hs == [A-{b}], 'D anchor')
            if key == 'DS':
                require(not possible or y == {4}, 'DS label')
            for size in range(len(possible)+1):
                for actual in choose(possible, size):
                    if len({v for e in actual for v in e}) != 2*size:
                        continue
                    require(size <= 2, 'D matching')
                    if key == 'DC':
                        dc_schedules += 1
                        missed = min(sum(e[1] == i for e in actual) for i in B)
                        require(missed == int(size == 2), 'DC fixed')
    return counts, dc_schedules



def geometry():
    triples = subsets(W, 3)
    edges = subsets(W, 2)
    pairs = [frozenset((i, j)) for i, j in choose(edges, 2) if not i & j]
    patterns = set()
    for d, c in ((d, c) for d in edges for c in edges if not d & c):
        for other in pairs:
            if any(len(e & d) != 1 or len(e & c) != 1 for e in other):
                continue
            markers = {d | e for e in other}
            require(len(markers) == 2, 'distinct anchor markers')
            occupied = other | {d, c}
            patterns.add(occupied)
            extra = [p for p in pairs if not p & occupied]
            require(not any(len(p | q | r) == 6 for p, q, r in choose(extra, 3)), 'extra pairs')
            for third in triples:
                available = markers | {third}
                for t in triples:
                    if t in available or c <= t or d <= t:
                        continue
                    require(not all(any(e <= v for v in available)
                                    for e in subsets(t, 2)), 'type zero with cycle')
    require(all(x & y for x, y in choose(patterns, 2)), 'two disjoint cycles')
    for m in (1, 2):
        for available in choose(triples, m):
            for t in triples:
                if all(any(e <= v for v in available) for e in subsets(t, 2)):
                    require(t in available, 'type zero without markers')
    for x, y in choose(triples, 2):
        require(any(all(any(v not in marker for marker in (x, y, z))
                        for v in W) for z in triples), 'prescribed labels')
    return len(patterns)


def savings(ignore_second=False, surcharge=0):
    """Integer units of 1/27. The second occurrence only needs pairwise independence."""
    lower = []
    cells = 0
    for m in range(1, 11):
        standard = F(27, 3**m) * sum(comb(m, i)*2**(m-i)*min(2, i) for i in range(m+1))
        gaps = []
        for h in range(int(m >= 2)+1):
            for g in range(min(m, 2 if h else 5)+1):
                f = 0 if m <= 2+h else 10-m
                cost = 6*g + 9*h + f + surcharge
                strict_lower = standard
                if (m, h, g) == (2, 1, 2) and not ignore_second:
                    strict_lower = 27 * 2 * (1-F(2, 3)**2)
                require(strict_lower > cost, 'strict block saving')
                gaps.append(strict_lower - cost)
                cells += 1
        lower.append(str(min(gaps)))
    return cells, lower


def random_checks():
    coupled = [a for a in product(range(3), repeat=3) if sum(a) % 3 == 1]
    require((0, 0, 0) not in coupled, 'three reciprocal hits')
    require(len(coupled) == 9, 'coupling size')
    for i, j in choose(range(3), 2):
        require(len({(v[i], v[j]) for v in coupled}) == 9, 'two choices')
    stars = []
    for r in (1, 2):
        buy = release = 0
        for draws in product(range(3), repeat=2*r):
            buy += any(draws[i:i+2] == (0, 0) for i in range(0, 2*r, 2))
            release += any(draws[i:i+2] == (1, 1) for i in range(0, 2*r, 2))
        require(buy == release, 'star involution')
        stars.append((buy, release, 3**(2*r)))
    require(1-2*F(2, 9) > 0, 'long-index saving')
    return stars


def rejects(fn, msg):
    try:
        fn()
    except ValueError as exc:
        require(str(exc) == msg, 'wrong rejection')
    else:
        raise ValueError('control survived')


def main():
    print('Nonmutual chain (profiles, insertions):', chain_audit())
    print('Slot profiles and DC schedules:', crossing_audit())
    print('Possible cycle edge sets:', geometry())
    print('Cells and worst surplus per M in units of 1/27:', savings())
    print('Star buys, releases, sample space:', random_checks())
    rejects(lambda: chain_audit(drop_last=True), 'live nonmutual crossing')
    rejects(lambda: crossing_audit(bad_exposure=True), 'CC')
    rejects(lambda: savings(ignore_second=True), 'strict block saving')
    rejects(lambda: savings(surcharge=1), 'strict block saving')
    print('PASS. Four altered tests rejected.')


if __name__ == '__main__':
    main()
