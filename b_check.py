"""Finite local checks for PACKING-PRICES.md. Python 3.10+, standard library.

The proof is independent of this program. In the choice test a candidate is
a four-set. Neither the two conflict rules nor the survivor table is an input.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subsets(s, k):
    return [frozenset(a) for a in combinations(sorted(s), k)]


def touch(a, b):
    return len(a & b) >= 3


def packing(rows):
    return all(not touch(a, b) for a, b in combinations(rows, 2))


def covered(T, labels):
    return any(L <= T for L in labels)


def local_payments():
    """Relabel U, its private alternatives, the escape and one more contact."""
    universe = range(9)
    rows = subsets(universe, 4)
    U = frozenset(range(4))
    H = U - {3}
    private = (H | {4}, H | {5})
    contacts = [R for R in rows if touch(R, U)]
    for P, Q in combinations(contacts, 2):
        if U not in (P, Q):
            require(touch(P, Q) == (U-P == U-Q or P-U == Q-U),
                    "wrong classification of private alternatives")

    def test(name, labels, choices, required):
        require(all(covered(R, labels) for R in (U, *choices)), name)
        for T in contacts:
            if not covered(T, labels):
                free = [x for x in choices if not touch(x, T)]
                require(len(free) >= required, name)

    test("all faces", subsets(U, 3), [], 1)
    test("book", [H], [H | {i} for i in (4, 5, 6)], 2)
    both = [U - {i} | {4} for i in (0, 1)]
    different = [U - {0}, U - {1}, {0, 1, 4}]
    test("different omissions", different, both, 2)
    require(all(covered(R, different) for R in subsets(U | {4}, 4)),
            "an extra private alternative escaped")
    checked = 0
    for h in H:
        test("single", [H, U - {h}, {3, 4, h}], private[:1], 1)
        labels = [H] + [U - {i} for i in H - {h}]
        test("same omission", labels, private, 1)
        for T in contacts:
            if covered(T, labels):
                continue
            free = [x for x in private if not touch(x, T)]
            if len(free) != 1:
                continue
            for V in rows:
                if not touch(V, T) or any(touch(V, x) for x in (U, *private)):
                    continue
                if {3, 4, 5} <= V and V & H and h not in V:
                    continue
                for Q in rows:
                    if Q == V or not touch(Q, V) or touch(Q, T) or touch(Q, U):
                        continue
                    checked += 1
                    require(not touch(free[0], Q), "isolated option blocked")
    require(checked == 3*2*2*3*11, "incomplete isolation test")
    print("Local payments passed. Isolation comparisons:", checked)


def options(t, clean):
    """Build candidates by intersections of actual four-sets."""
    fresh = 2*t if clean else 2*t-1
    T = frozenset(range(4))
    rows = [T - {i} | {4+i} for i in range(t)]
    require(packing(rows), "contact rows fail the packing test")
    pool = subsets(range(4+t+fresh), 4)
    candidates = []
    for i, U in enumerate(rows):
        if clean:
            require(all(len((U-{3}) & V) < 2 for V in rows if V != U),
                    "base not clean")
        L = [P for P in pool if P != U and not touch(P, T)
             and [j for j, V in enumerate(rows) if touch(P, V)] == [i]
             and (not clean or U-{3} <= P)]
        candidates.append(L)
    return candidates


def choose_test(t):
    """Test one singleton and two touching options at every other position.

    For each selection from the first t-1 lists, store the compatible final
    candidates as bits. Take the union over selections. Each possible final
    list must intersect this union.
    """
    C = options(t, False)
    fresh = 2*t - 1
    count = 3*fresh + 2*(t-1)
    pairs = ((t-1)*comb(fresh+t-2, 2) + (4-t)*comb(fresh+t-1, 2)
             + 3*fresh + (t-1))
    L = [[(P,) for P in C[0]]]
    for choices in C[1:]:
        L.append([(P, Q) for P, Q in combinations(choices, 2) if touch(P, Q)])
    require(all(len(x) == count for x in C), "candidate count")
    require(all(len(x) == pairs for x in L[1:]), "two-option list count")
    index = {x: 1 << i for i, x in enumerate(C[-1])}
    last = [sum(index[x] for x in pair) for pair in L[-1]]
    all_last = sum(index.values())
    allowed = {x: sum(bit for y, bit in index.items() if not touch(x, y))
               for choices in C[:-1] for x in choices}

    @lru_cache(None)
    def compatible(prefix):
        if not packing(prefix):
            return 0
        mask = all_last
        for x in prefix:
            mask &= allowed[x]
        return mask

    @lru_cache(None)
    def hit_each(mask):
        return all(mask & pair for pair in last)

    tested = 0
    for lists in product(*L[:-1]):
        viable = 0
        for prefix in product(*lists):
            viable |= compatible(prefix)
            if viable == all_last:
                break
        require(hit_each(viable), "no simultaneous choice")
        tested += len(last)
    require(tested == count*pairs**(t-1), "list tuples omitted")
    print("General", t, "options", count, "list tuples", tested)


def clean_test(t):
    C = options(t, True)
    L = [list(combinations(c, 2)) for c in C]
    require(all(len(c) == 3*t-1 for c in C), "clean option count")
    tested = 0
    minimum = 2**t
    for lists in product(*L):
        minimum = min(minimum, sum(packing(p) for p in product(*lists)))
        tested += 1
    require(tested == comb(3*t-1, 2)**t, "clean list tuples omitted")
    require(4*minimum >= (4-comb(t, 2))*2**t, "clean union bound")
    print("Clean", t, "list tuples", tested, "minimum choices", minimum)


def controls():
    """Two genuine failure modes if a hypothesis or a payment is dropped."""
    def rows(*words):
        return [frozenset(map(int, word)) for word in words]

    T, A, B, P, Q = rows("0123", "1234", "0235", "2346", "2356")
    require(packing((A, B)) and all(touch(R, T) for R in (A, B))
            and touch(P, A) and touch(Q, B)
            and not touch(P, B) and not touch(Q, A)
            and not touch(P, T) and not touch(Q, T) and touch(P, Q),
            "two-singleton control")

    U, V, E, F, T, R = rows("0123", "1345", "0124", "0125", "1234", "0145")
    require(packing((U, V)) and not any(packing(g) for g in
            combinations((U, V, E, F, T, R), 3)), "maximum packing control")
    require(all(touch(x, U) and not touch(x, V) for x in (E, F))
            and touch(R, V) and not touch(R, U)
            and touch(T, U) and touch(T, V), "private alternatives control")
    require(touch(T, E) and not touch(T, F) and not touch(T, R) and touch(F, R),
            "forced conflict control")
    # At U the prescribed h is 1. At V take h = 1 for the single replacement.
    wrong = rows("012", "023", "013", "145", "345", "013")
    right = rows("012", "123", "013", "145", "345", "013")
    require(not covered(T, wrong) and covered(T, right), "choice of h")
    print("Controls passed. Two singletons can clash. The choice of h matters.")


if __name__ == "__main__":
    local_payments()
    for t in range(1, 5):
        choose_test(t)
    for t in range(1, 4):
        clean_test(t)
    controls()
