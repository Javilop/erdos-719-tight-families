#!/usr/bin/env python3
"""Finite checks for Tight families of four-sets and the bound through twenty-nine.

Python 3.10 or later, standard library only. Local profiles use a bounded
universe. The paper proves the unrestricted point-link lemma analytically.
The earlier small-link estimates and design packings are inputs, not checked
again here. All tests are active even when Python runs with -O.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb


class CheckFailure(ValueError):
    """Reject an invalid profile, estimate, or verification result."""


def require(condition, reason):
    if not condition:
        raise CheckFailure(reason)


def mask(points):
    return sum(1 << x for x in set(points))


def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def subsets(n, size):
    return [mask(points) for points in combinations(range(n), size)]


def nonempty(domain):
    return [s for k in range(1, len(domain) + 1)
            for s in combinations(domain, k)]


def touches(x, y):
    return (x & y).bit_count() >= 3


def obstructs(block, new_rows):
    """Test all five possible block rows, without using the case split."""
    return all(any(touches(block ^ (1 << x), row) for row in new_rows)
               for x in members(block))


def check_two_owners():
    # Points a,b,c,u,v, three further names, z.
    z = 8
    q = (mask((1, 2, 3)), mask((0, 2, 4)))
    blocks = [w for w in subsets(9, 5)
              if all(not touches(w, f | (1 << z)) for f in q)]
    count = 0
    for a, b in product((4, 5, 6, 7), (3, 5, 6, 7)):
        rows = (q[0] | (1 << a), q[1] | (1 << b), 7 | (1 << z))
        require(touches(*rows[:2]) == (a == 4 and b == 3), "two-owner collision")
        if not touches(*rows[:2]):
            require(not any(obstructs(w, rows) for w in blocks), "two-owner block")
        count += 1
    return count


# The positions are a=0, b=1, c=2, u=3, v=4, w=5, z=9.
# The possible exterior names are 6,7,8. A profile specifies all allowed
# options Y at the three owners. A blocked tip at owner i, if present, is i.
OWNERS = (0, 1, 2)
OTHER = tuple(tuple(j for j in OWNERS if j != i) for i in OWNERS)
Q = tuple(mask((*OTHER[i], i + 3)) for i in OWNERS)
T = mask(OWNERS)
Z = 1 << 9
DOMAINS = tuple(tuple(j + 3 for j in OTHER[i]) + (6, 7, 8) for i in OWNERS)
PAIRS = tuple(combinations(OWNERS, 2))


def reciprocal(y):
    return any(y[i] == (j + 3,) and y[j] == (i + 3,) for i, j in PAIRS)


def describe_obstruction(w, x, wrong_forbidden=False):
    """Confirm the contact shape and forbidden anchor option of Section 4."""
    require(not w & Z, "obstructing block through z")
    if w & T == T:
        require(all(a >= 6 and w & (1 << a) for a in x), "type 0 options")
        return
    missing = tuple(members(T & ~w))
    require(len(missing) == 1, "wrong number of missing points")
    k, = missing
    i, j = OTHER[k]
    outside = tuple(members(w & ~63))
    require(len(outside) == 1, "wrong exterior size")
    l, = outside
    require(w == mask((i, j, i + 3, j + 3, l)), "wrong support slots")
    require(x[i] in (j + 3, l) and x[j] in (i + 3, l), "support options")
    require(x[k] in (i + 3, j + 3, l), "anchor options")
    require(x[i] == l or x[j] == l, "clashing supports")
    forbidden = j + 3 if x[i] != l else i + 3 if x[j] != l else l
    if wrong_forbidden and x[i] == x[j] == l:
        forbidden = j + 3
    require(x[k] != forbidden, "forbidden anchor option")


def obstruction_table(wrong_forbidden=False):
    blocks = [w for w in subsets(10, 5) if all(not touches(w, f | Z) for f in Q)]
    legal = {}
    for x in product(*DOMAINS):
        alternatives = tuple(Q[i] | (1 << x[i]) for i in OWNERS)
        clash = any(touches(alternatives[i], alternatives[j]) for i, j in PAIRS)
        require(clash == any(x[i] == j + 3 and x[j] == i + 3 for i, j in PAIRS),
                "three-owner collision")
        if not clash:
            rows = alternatives + (T | Z,)
            legal[x] = {w for w in blocks if obstructs(w, rows)}
            for w in legal[x]:
                describe_obstruction(w, x, wrong_forbidden)
    return legal


def can_mix(a, b):
    """Can two different obstructing blocks belong to the same system?"""
    return any((w & t).bit_count() <= 2 for w in a for t in b)


def destinations(i, x, w):
    """Possible arrow destinations, represented by triples, with 0 for none."""
    if len(x) != 2:
        return (0,)
    tips = mask(x)
    for j in OTHER[i]:
        if (Q[j] & tips) == tips:
            return (Q[j],)
    possible = [0]
    for b in members(Q[i]):
        dest = tips | (1 << b)
        if all((q & dest).bit_count() <= 1 for q in Q) and not touches(dest, w):
            possible.append(dest)
    return tuple(possible)


def verify_arrows(y, w, kind, k, counts):
    """Enumerate possible blocked tips and compatible local destinations."""
    for blocked in range(8):
        x = tuple(y[i] + ((i,) if blocked & (1 << i) else ()) for i in OWNERS)
        counts["profiles"] += 1
        choices = tuple(destinations(i, x[i], w) for i in OWNERS)
        for dest in product(*choices):
            if any(dest[i] != dest[j] and (dest[i] & dest[j]).bit_count() >= 2
                   for i, j in PAIRS):
                continue
            counts["assignments"] += 1
            shared = tuple(Q[i] & dest[i] for i in OWNERS)
            for i in OWNERS:
                if not dest[i]:
                    continue
                counts["arrows"] += 1
                opposite = shared[i] == 1 << (i + 3)
                j = Q.index(dest[i]) if dest[i] in Q else -1
                crossing = j >= 0
                if crossing and shared[j] == shared[i]:
                    require(dest[j] == Q[i], "nonmutual chain")
                if kind == "star":
                    if len(y[i]) == 2:
                        require(opposite, "star centre")
                    else:
                        require(crossing and len(y[j]) == 2, "star support")
                elif kind == "zero":
                    require(opposite, "type 0 arrow")
                elif i == k:
                    require(opposite or crossing, "anchor arrow")
                elif mask(x[i]) & ~w == 0:
                    require(crossing and j != k and not dest[j], "ordinary arrow")
                else:
                    require(dest[k] == Q[i] if dest[k] else len(x[k]) == 1,
                            "anchor at exceptional support")
def check_profiles():
    legal = obstruction_table()
    counts = Counter()
    arrows = Counter()
    for y in product(*(nonempty(d) for d in DOMAINS)):
        if reciprocal(y):
            counts["reciprocal"] += 1
            continue
        choices = [legal[x] for x in product(*y) if x in legal]
        if not choices:
            require(any(len(y[i]) == 2 and
                        all(j + 3 in y[i] and y[j] == (i + 3,) for j in OTHER[i])
                        for i in OWNERS), "missing star")
            counts["star"] += 1
            verify_arrows(y, 0, "star", -1, arrows)
            continue
        if not all(choices):
            counts["unobstructed"] += 1
            continue
        common = set.intersection(*choices)
        different = tuple(combinations(choices, 2))
        if not common:
            require(any(a.isdisjoint(b) and not can_mix(a, b) for a, b in different),
                    "mixed obstructions without a local contradiction")
            counts["incompatible"] += 1
            continue
        require(not any(can_mix(a, b) for a, b in different), "mixing separate blocks")
        w = min(common)
        if w & T == T:
            require(all(x >= 6 and w & (1 << x) for row in y for x in row),
                    "type 0 profile")
            counts["zero"] += 1
            verify_arrows(y, w, "zero", -1, arrows)
            continue
        k, = members(T & ~w)
        i, j = OTHER[k]
        l, = members(w & ~63)
        verify_arrows(y, w, "second", k, arrows)
        require(len(y[k]) <= 2 and not mask(y[k]) & ~w, "anchor size")
        exceptional = [s for s in OTHER[k] if mask(y[s]) & ~w]
        require(len(exceptional) <= 1, "two exceptional supports")
        if exceptional:
            d, = exceptional
            s = i + j - d
            require(mask(y[d]) & ~w == 1 << (k + 3) and y[k] == (d + 3,),
                    "exceptional support forcing")
            require(l in y[s], "partner of exceptional support")
            counts["exceptional"] += 1
        else:
            counts["ordinary"] += 1
        if i + 3 in y[k] and j + 3 in y[k]:
            require(y[i] == y[j] == (l,), "three-tip anchor")
        require(not all(l in options for options in y), "three exterior tips")
        require(exceptional or len(y[i]) < 2 or len(y[j]) < 2,
                "two fully exposed supports")
    require(counts == {"reciprocal": 93, "unobstructed": 29053, "incompatible": 375,
                       "star": 3, "zero": 78, "ordinary": 126, "exceptional": 63},
            "profile counts")
    require(arrows == {"profiles": 2160, "assignments": 4047, "arrows": 3531},
            "arrow counts")
    print("Three-owner profiles", sum(counts.values()), dict(sorted(counts.items())))
    print("Arrow checks", dict(sorted(arrows.items())))


EDGES = subsets(5, 2)
TRIPLES = subsets(5, 3)


def slot_graphs(expected=(0, 0, 0, 1, 1, 2, 4, 4, 5, 7, 10)):
    """Test Sections 15 and 17 on all simple graphs on five points."""
    matchings = [mask((i, j)) for i, j in combinations(range(10), 2)
                 if EDGES[i] & EDGES[j] == 0]

    def support(pair):
        i, j = members(pair)
        return EDGES[i] | EDGES[j]

    cycles = [(a, b) for a, b in combinations(matchings, 2)
              if not a & b and support(a) == support(b)]
    require(len(cycles) == 15, "cycle catalogue")
    for a, b in cycles:
        cycle = a | b
        require(all(cycle & (c | d) for c, d in cycles), "disjoint four-cycles")
        others = [x for x in matchings if not cycle & x]
        require(not any(not (x & y or x & z or y & z)
                        for x, y, z in combinations(others, 3)), "three extra pairs")
    maxima = [0] * 11
    triangles = [mask(i for i, e in enumerate(EDGES) if e & t == e) for t in TRIPLES]
    for g in range(1 << 10):
        d = g.bit_count()
        f = sum(g & t == t for t in triangles)
        maxima[d] = max(maxima[d], f)
        if d <= 6 and f > 2:
            require(not any((g & a == a and not g & b) or
                            (g & b == b and not g & a) for a, b in cycles),
                    "three triangles with two anchor slots")
    require(tuple(maxima) == tuple(expected), "triangle table")
    return maxima


def check_budget(maxima, extra_cost=0):
    # All costs are in units of 1/27. The binomial sum is evaluated in
    # integers after multiplying by 3**m. No rounded probabilities are used.
    totals = []
    count = 0
    for m in range(1, 11):
        numerator = sum(min(2, j) * comb(m, j) * 2 ** (m - j) for j in range(m + 1))
        require(numerator == 2 * 3**m - 2 * 2**m - m * 2**(m - 1), "binomial sum")
        largest = 0
        for h in range(2):
            if h and m < 2:
                continue
            for d in range(m, min(3 * m, 10 - 2 * h) + 1):
                f = min(maxima[d], 10 - m, 2 if h and d <= 6 else 10)
                for g in range(min(m, 2 if h else 5) + 1):
                    cost = 6 * g + 3 * h + f + extra_cost
                    require(cost * 3**m < 27 * numerator, "block slack")
                    largest = max(largest, cost)
                    count += 1
        totals.append(largest)
    require(totals == [7, 17, 25, 30, 35, 34, 33, 32, 31, 30], "cost maxima")
    return count, totals


def check_coupling(residue=1):
    choices = [(a, b, (residue - a - b) % 3) for a, b in product(range(3), repeat=2)]
    for i, j in PAIRS:
        require(len({(r[i], r[j]) for r in choices}) == 9, "coupled independence")
    require((0, 0, 0) not in choices, "triple marker hit")


def check_repetitions(allow_triple=False):
    for edges, hits in product(range(8), repeat=2):
        if not allow_triple and edges == hits == 7:
            continue
        # The edge indexed by i joins the other two vertices.
        charges = sum(bool(edges & (1 << i)) and
                      all(hits & (1 << j) for j in OTHER[i]) for i in OWNERS)
        require(charges <= max(0, hits.bit_count() - 1), "duplicate saving")


def check_prescriptions(allow_extra=True):
    rows = subsets(5, 4)
    for a, b in combinations(TRIPLES, 2):
        require(any(all(any(t & row == t for t in (a, b, c)) for row in rows)
                    for c in (TRIPLES if allow_extra else [a])), "prescribed labels")
def price_rows(use_two=True, use_forest=True):
    """Enumerate all integer choices allowed by Sections 22-24."""
    for m in range(1, 24):
        for b in range(m // 3 + 1):
            for ell in range(b + 1):
                for s in range(m - 3 * b + 1):
                    for a in range(m - b - s + 1):
                        z = m - b - s - a
                        if 3 * b + s + int(a > 0) > m:
                            continue
                        for k in range(int(a > 0), a + 1):
                            j = k if k <= 1 else 1 + (k + 1) // 2
                            if use_forest and 3 * ell + j > m:
                                continue
                            c = (a + k) // 2
                            if use_two and k <= 2:
                                c = min(c, 2 * k)
                            yield m, b, ell, s, a, z, c


def check_prices(use_two=True, use_forest=True, bound=348):
    count = 0
    maxima = [0] * 5
    for m, b, ell, s, a, z, c in price_rows(use_two, use_forest):
        count += 1
        for n in range(12, 17):
            total = 12 * m + (n - 6) * b + 2 * s + c - (n - 10) * (b - ell)
            require(total <= 14 * m + (n - 10) * ell - int(a > 0) - z, "support price")
            if n == 14:
                require(total <= 349 and (total - 23 * n) // 2 <= 13, "order fourteen")
            elif n == 15:
                require(total <= bound and (m == 23 or total < 345), "order fifteen")
            elif n == 16:
                require(total < 23 * n, "order sixteen")
            maxima[n - 12] = max(maxima[n - 12], total)
    require(count == 166921, "price count")
    require(maxima == [331, 336, 342, 348, 354], "price maxima")
    return count, maxima


def check_boundary(clean_limit=3):
    require(all(c <= clean_limit for c in range(12) if 33 - 3 * c >= 23),
            "clean book bound")
    require(33 - 2 * clean_limit + 14 * 23 > 348, "boundary contradiction")
    require(11 + 23 + 3 * 11 < 3 * 23, "extension to a maximum packing")


def check_designs(designs=(51, 65, 91), links=(78, 78, 73)):
    lower = []
    upper = []
    for n, d, link in zip((12, 13, 14), designs, links):
        lower.append(n * link)
        upper.append(4 * (23 * comb(n, 4) // d))
        require(lower[-1] > upper[-1], "small link comparison")
    require(lower == [936, 1014, 1022] and upper == [892, 1012, 1012], "design totals")
    return lower, upper



# Extension beyond 23. The following table is the previously certified
# graph estimate from Sections 8-9 of Conflicts of private replacements
# and twenty-three four-sets, for orders 5,...,12 in that order.
GRAPH = (
    (10, 14, 16, 18, 19, 20, 23, 21),
    (8, 12, 14, 16, 18, 19, 22, 21),
    (8, 11, 12, 15, 17, 19, 21, 17),
    (8, 11, 12, 13, 14, 16, 20, 17),
    (8, 11, 12, 13, 14, 15, 16, 17),
)


def graph_floor(p, q):
    if q == 0:
        return 0
    require(p >= 11 and 5 <= q <= 15, "graph parameters")
    if q > 12:
        return q + 1
    return GRAPH[min(p, 15) - 11][q - 5]


def support_caps():
    caps = [0] * 6
    for m in range(24, 30):
        for b in range((m - 1) // 3 + 1):
            for ell in range(b + 1):
                for s in range(m - 3 * b):
                    for a in range(m - b - s + 1):
                        if 3 * b + s + int(a > 0) >= m:
                            continue
                        for k in range(int(a > 0), a + 1):
                            j = k if k <= 1 else 1 + (k + 1) // 2
                            if 3 * ell + j >= m:
                                continue
                            c = (a + k) // 2
                            if k <= 9:
                                c = min(c, 2 * k)
                            for n in range(13, 19):
                                bound = 12 * m + (n - 6) * b + 2 * s + c - (n - 10) * (b - ell)
                                caps[n - 13] = max(caps[n - 13], bound)
    require(caps == [423, 430, 438, 446, 454, 462], "strict support caps")
    require(caps[-1] < 26 * 18, "order eighteen")
    for p in range(12, 30):
        require(3 * p - 2 * ((p - 2) // 3) >= 2 * p + 6, "tailored packing")
    print("Strict support caps for 13 through 18", caps)
    return caps


def residual_floor(p, q):
    """Minimum remaining edge count after deleting both ends of any edge."""
    outcomes = []
    for j in range(min(4, p - 12) + 1):
        left = q - 2 - 2 * j
        if left < 0:
            continue
        lost = 0 if p == 12 else 1 if j == 1 else j + 1
        for r in range(max(0, left - lost), left + 1):
            if r == 0 or r >= 5:
                outcomes.append(2 * j + graph_floor(p - 1 - j, r))
    return min(outcomes, default=None)


def graph_constraints(p, q):
    """Return a lower bound for g and one for g - d(x) - d(y) + 1."""
    floor = residual_floor(p, q)
    if floor is None:
        return None
    least = max(graph_floor(p, q), -(-(floor - 1) * q // (q - 4)))
    if q == 8 and p == 13:
        # At most eight edges lose a vertex to isolation. No matching
        # of size one can be removed after the first two ends.
        while least < 19:
            require(least * (least + 2) < 24 * least - 64, "order eight averaging")
            least += 1
    return least, floor


def order_twenty(perturb=False):
    """Double the lines and circles on the affine plane of order three."""
    points = tuple(range(9))
    base = set()
    for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)):
        for t in range(3):
            line = tuple(i for i in points if (a * (i // 3) + b * (i % 3)) % 3 == t)
            base.add(line + (9,))
    for c in points:
        for t in (1, 2):
            circle = tuple(i for i in points
                           if ((i // 3 - c // 3) ** 2 + (i % 3 - c % 3) ** 2) % 3 == t)
            base.add(circle)
    require(len(base) == 30 and all(len(b) == 4 for b in base), "base blocks")
    blocks = [(2 * i, 2 * i + 1, 2 * j, 2 * j + 1) for i, j in combinations(range(10), 2)]
    for row in sorted(base):
        for bits in product(range(2), repeat=4):
            if sum(bits) % 2 == 0:
                blocks.append(tuple(2 * i + b for i, b in zip(row, bits)))
    if perturb:
        blocks.pop()
    triples = Counter(t for b in blocks for t in combinations(b, 3))
    require(triples == Counter(combinations(range(20), 3)), "twenty-point design")
    return len(blocks)


# Integer lower bounds in hundredths of a unit, in order q=5,...,12,14,15
# for D=11,13,17 respectively. Zero denotes an impossible order.
# The five rows stand for p=12,13,14,15 and p>=16.
TARGETS = {
    11: (
        (0, 0, 2145, 2720, 2755, 2970, 3040, 3110),
        (1050, 0, 1825, 1970, 2250, 2245, 2685, 2875),
        (1050, 1300, 1415, 1535, 1655, 2025, 2480, 2450),
        (1050, 1300, 1415, 1535, 1655, 1775, 1895, 2015),
        (1050, 1300, 1415, 1535, 1655, 1775, 1895, 2015),
    ),
    13: (
        (0, 0, 2245, 2800, 2885, 3115, 3195, 3195, 3150, 2900),
        (1185, 0, 1965, 2085, 2420, 2450, 2850, 3025, 3065, 2900),
        (1185, 1445, 1565, 1695, 1830, 2225, 2660, 2595, 2620, 2675),
        (1185, 1445, 1565, 1695, 1830, 1965, 2095, 2230, 2500, 2555),
        (1185, 1445, 1565, 1695, 1830, 1965, 2095, 2230, 2330, 2475),
    ),
    17: (
        (0, 0, 2530, 3075, 3250, 3395, 3395, 3395, 2800, 2800, 2800),
        (1265, 0, 2300, 2400, 2795, 2855, 3290, 3395, 2800, 2800, 2800),
        (1265, 1740, 1745, 1890, 2035, 2515, 3060, 3085, 2800, 2800, 2800),
        (1265, 1740, 1745, 1890, 2035, 2180, 2325, 2470, 2695, 2695, 2800),
        (1265, 1740, 1745, 1890, 2035, 2180, 2325, 2470, 2375, 2535, 2695),
    ),
}
SCALE = 100000


def price(d, degrees):
    """Geometric sum after conditioning on row absence. Keep the order optimal."""
    p = Fraction(d - 1, d)
    for i, a in enumerate(sorted(degrees, reverse=True), start=1):
        p *= max(Fraction(0), 1 - Fraction(a - 1, d - i))
    return 1 / (1 - p)


def edge_weights(d, perturb=False):
    # The symmetric formula is just a choice of coefficients. Its
    # feasibility is verified against every sorted degree quadruple.
    def trial(s, a, b):
        a, b = max(a, s), max(b, s)
        return 2 * price(d, (a, a, a, b)) - price(d, (a, a, a, a))

    weights = [[0] * (d + 1) for _ in range(d + 1)]
    for a, b in combinations_with_replacement(range(2, d + 1), 2):
        value = trial(4, a, b)
        if d != 17:
            value = (3 * trial(3, a, b) + value) / 4
        weights[a][b] = weights[b][a] = int(SCALE * value)
        require(weights[a][b] > 0, "positive edge price")
    if perturb:
        weights[4][4] += SCALE
    count = 0
    for ds in combinations_with_replacement(range(2, d + 1), 4):
        total = sum(weights[a][b] for a, b in combinations(ds, 2))
        require(total <= 6 * SCALE * price(d, ds), "design price")
        count += 1
    require(count == comb(d + 2, 4), "quadruple count")
    return weights, count



def short_lists(q, g, limit, weights, target):
    """Nonincreasing degree lists surviving the necessary graph inequalities.

    The first i vertices have total degree at most g + e(i) - (q-2i+1),
    where e(i) counts the pairs among them allowed by the endpoint sum
    limit. The square sum is at most g times that limit.
    """
    degrees = []
    limit = min(limit, 2 * (q - 1))

    # m[b] lower-bounds the price of an edge with both degrees <= b.
    m = [10 * SCALE, 10 * SCALE]
    for b in range(2, q):
        m.append(min([m[-1]] + [weights[a][b] for a in range(2, b + 1)
                                if a + b <= limit]))

    def search(left, slots, upper, room, allowed, price_bound):
        if not slots:
            if left:
                return
            # The first i degrees cannot exceed the number of oriented
            # incidences inside this set plus all available outside ends.
            high = 0
            for i, d in enumerate(degrees, start=1):
                high += d
                total = i * (i - 1)
                for x in degrees[i:]:
                    total += min(x, i)
                if high > total:
                    return
            yield degrees
            return
        if left < 2 * slots or left > upper * slots:
            return
        mean, extra = divmod(left, slots)
        if room < slots * mean * mean + extra * (2 * mean + 1):
            return
        i = q - slots + 1
        for d in range((left + slots - 1) // slots, min(upper, left - 2 * (slots - 1)) + 1):
            # All possible neighbours among earlier vertices are counted.
            # Even with all later ones available, d must still be attainable.
            added = 0
            for x in reversed(degrees):
                if d + x > limit:
                    break
                added += 1
            if added + slots - 1 < d:
                continue
            inside = allowed + added
            high = 2 * g - left + d
            if high > g + inside - max(0, q - 2 * i + 1):
                continue
            if i == 1:
                new_price = g * m[d]
            else:
                # Edges outside the first i-1 have both endpoints at
                # degree <= d. Count them by degree sum and by Section 28.
                outside = max(0, left - g, q - 2 * (i - 1) + 1)
                new_price = price_bound + outside * (m[d] - m[upper])
            if new_price >= target:
                continue
            degrees.append(d)
            yield from search(left - d, slots - 1, d, room - d * d, inside, new_price)
            degrees.pop()

    yield from search(2 * g, q, min(q - 1, limit - 2), g * limit, 0, 0)


def price_orders(weights, q, limit):
    """For each endpoint degree, permitted partner degrees in price order."""
    rows = {}
    for d in range(2, q):
        rows[d] = sorted((weights[d][e], e) for e in range(2, q)
                         if d + e <= limit)
    return rows


def enough_weight(frequencies, orders, twice_target):
    # Every vertex uses distinct neighbours. Price a vertex by its cheapest
    # allowed neighbours in the degree list, excluding itself. Actual
    # choices at different vertices need not agree in this relaxation.
    remaining = twice_target
    for degree, number in frequencies.items():
        required = degree
        for weight, other in orders[degree]:
            available = frequencies.get(other, 0) - (degree == other)
            if available <= 0:
                continue
            used = min(available, required)
            remaining -= used * weight * number
            required -= used
            if not required:
                break
        if required or remaining <= 0:
            return True
    return False


def graph_prices():
    weights = {}
    for d in TARGETS:
        weights[d], count = edge_weights(d)
        print("Degree quadruples for denominator", d, count)
    masks = []
    for q in range(5, 16):
        # A single enumeration per design size certifies all targets
        # with the same edge count and endpoint degree limit.
        jobs = {}
        for p in range(12, 17):
            test = graph_constraints(p, q)
            if p == 16:
                for larger in range(17, 30):
                    require(graph_constraints(larger, q) == test, "last graph row")
            for d, table in TARGETS.items():
                if q > len(table[0]) + 4:
                    continue
                target = table[p - 12][q - 5] * (SCALE // 100)
                require((test is None) == (target == 0), "excluded graph order")
                if test is None:
                    continue
                least, floor = test
                for g in range(least, comb(q, 2) + 1):
                    limit = min(2 * (q - 1), g + 1 - floor)
                    possible = [weights[d][a][b] for a in range(2, q)
                                for b in range(a, q) if a + b <= limit]
                    if not possible or g * min(possible) >= target:
                        continue
                    bounds = jobs.setdefault((g, limit), {})
                    bounds[d] = max(bounds.get(d, 0), target)
        tested = 0
        for (g, limit), bounds in sorted(jobs.items()):
            for d, target in sorted(bounds.items()):
                orders = price_orders(weights[d], q, limit)
                for degrees in short_lists(q, g, limit, weights[d], target):
                    tested += 1
                    if not enough_weight(Counter(degrees), orders, 2 * target):
                        raise CheckFailure("graph price " + str((q, g, limit, degrees, d)))
        masks.append(tested)
    print("Graph degree profiles by order 5 through 15", masks)


INF = 10 ** 6


def internal(h):
    return (h - 1) ** 2 // 4


@cache
def shadow_edges(h, t, minimum):
    """Lower bound on edges when every cut has at least t internal edges."""
    if t > internal(h) or minimum >= h:
        return INF
    if t <= 0:
        return (h * minimum + 1) // 2

    best = INF
    for degree in range(minimum, h):
        # The neighbours up to a balanced larger side can all be put
        # opposite this minimum-degree vertex.
        if t > internal(h - 1) + max(0, degree - h // 2):
            continue
        bound = (h * degree + 1) // 2
        bound = max(bound, (t * comb(h, 2) + internal(h) - 1) // internal(h))
        if h == 11 and t >= 23:
            bound = max(bound, 30 + t)
        if h == 12:
            if degree >= 4:
                for threshold, cost in ((20, 50), (21, 51), (22, 54), (23, 56)):
                    if t >= threshold:
                        bound = max(bound, cost)
            if degree >= 5 and t >= 25:
                bound = max(bound, 60)
            if t >= 27:
                bound = max(bound, 36 + t)
        if h == 13:
            if t >= 30 and degree >= 5:
                bound = max(bound, 70)
            if t >= 32:
                bound = max(bound, 42 + t)
        lower = shadow_edges(h - 1, t - degree // 2, max(0, degree - 1))
        best = min(best, max(bound, degree + lower))
    return best


def link_floor(h, p, table, remaining):
    """Minimise summed pair prices, using the other ends' packing budgets."""
    first = shadow_edges(h, 2 * p + 2, 5)
    if first > comb(h, 2):
        return None
    choices = []
    for q in range(5, h):
        here = table[p - 12][q - 5]
        if not here:
            continue
        best = INF
        for excess, row in enumerate(table):
            other = row[q - 5]
            if not other:
                continue
            cost = max(here, other)
            if cost < best:  # Higher excess at no smaller cost is dominated.
                choices.append((q, excess, cost))
                best = cost

    # List of neighbours. Keep only the least cost at each (degree sum,
    # total excess). No graphicality assumption is needed in this relaxation.
    states = {(0, 0): 0}
    for i in range(h):
        more = {}
        for (total, used), cost in states.items():
            if total + (h - i) * (h - 1) < 2 * first:
                continue
            for q, excess, value in choices:
                if used + excess > remaining:
                    continue
                key = (total + q, used + excess)
                if cost + value < more.get(key, INF):
                    more[key] = cost + value
        states = more
    return min((v for (degree_sum, _), v in states.items()
                if degree_sum >= 2 * first and degree_sum % 2 == 0), default=None)


def check_links(caps, alter=None):
    lines = {13: (29700, 0), 14: (27700, 0), 15: (32600, 1640),
             16: (34000, 6900), 17: (36000, 2600)}
    if alter:
        lines.update(alter)
    for h in range(12, 17):
        cuts = [shadow_edges(h, t, 5) for t in range(26, 35, 2)]
        print("Shadow lower bounds at", h, [x if x < INF else None for x in cuts])
    for n, (intercept, slope) in lines.items():
        d = 11 if n <= 14 else 13 if n <= 16 else 17
        excess = (caps[n - 13] - 26 * n - 4) // 2
        lows = []
        for p in range(12, 17):
            bounds = [link_floor(h, p, TARGETS[d], excess - (p - 12)) for h in range(12, n)]
            present = [v for v in bounds if v is not None]
            lows.append(min(present) if present else None)
            if present:
                require(min(present) >= intercept - (p - 12) * slope, "link comparison")
        lower = n * intercept - slope * excess
        upper = 100 * 12 * 29 * d
        require(lower > upper, "total weighted comparison")
        print("Order", n, "link bounds in hundredths", lows,
              "final comparison in hundredths", lower, ">", upper)


def positive():
    print("Two-owner assignments", check_two_owners())
    check_profiles()
    check_coupling()
    check_repetitions()
    check_prescriptions()
    print("Coupling, duplicate savings and prescribed labels passed")
    maxima = slot_graphs()
    print("Slot graphs", 1 << 10, maxima)
    print("Block budgets and maximum costs", *check_budget(maxima))
    print("Price rows per order and maxima for 12 through 16", *check_prices())
    check_boundary()
    print("Lower and upper bounds on four times the family size", *check_designs())
    caps = support_caps()
    print("Design rows at order twenty", order_twenty())
    graph_prices()
    check_links(caps)
    print("All checks passed")


def negative():
    maxima = slot_graphs()
    caps = [423, 430, 438, 446, 454, 462]
    tests = [
        ("increase a design weight on 14 points", "design price",
         lambda: edge_weights(11, True)),
        ("increase a design weight on 16 points", "design price",
         lambda: edge_weights(13, True)),
        ("increase a design weight on 20 points", "design price",
         lambda: edge_weights(17, True)),
        ("remove a row from the order-twenty design", "twenty-point design",
         lambda: order_twenty(True)),
        ("raise a link claim", "link comparison", lambda: check_links(caps, {13: (29800, 0)})),
        ("lower a summation bound", "total weighted comparison",
         lambda: check_links(caps, {13: (29000, 0)})),
        ("alter a forbidden option", "forbidden anchor option", lambda: obstruction_table(True)),
        ("alter the coupling", "triple marker hit", lambda: check_coupling(0)),
        ("allow a triple hit", "duplicate saving", lambda: check_repetitions(True)),
        ("remove the third label", "prescribed labels", lambda: check_prescriptions(False)),
        ("alter the triangle table", "triangle table", lambda: slot_graphs(maxima[:-1] + [9])),
        ("charge an extra unit", "block slack", lambda: check_budget(maxima, 1)),
        ("omit the two-row bound", "order fifteen", lambda: check_prices(use_two=False)),
        ("omit the forest bound", "order fifteen", lambda: check_prices(use_forest=False)),
        ("lower the price cap", "order fifteen", lambda: check_prices(bound=347)),
        ("allow a fourth clean book", "boundary contradiction", lambda: check_boundary(4)),
        ("weaken the design", "small link comparison", lambda: check_designs((51, 64, 91))),
        ("weaken the full link", "small link comparison",
         lambda: check_designs(links=(78, 78, 72))),
    ]
    for name, why, test in tests:
        try:
            test()
        except CheckFailure as exc:
            if str(exc) != why:
                raise
            print("Rejected", name)
        else:
            raise CheckFailure("undetected mutation " + name)
    print("Negative controls rejected", len(tests), "of", len(tests))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--negative", action="store_true", help="run the mutation tests")
    args = parser.parse_args()
    if args.negative:
        negative()
    else:
        positive()
