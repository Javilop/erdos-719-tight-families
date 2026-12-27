"""Small independent checks for SL. Python 3.10+.

No graph witnesses are regenerated. Count graph classes by cycle type,
test seven explicit examples and redo the integer bound on thirteen points.
By default also generate the four small residual batches without geng.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod

W = {
    11: (10, 14, 16, 18, 19, 20, 23, 21),
    12: (8, 12, 14, 16, 18, 19, 22, 21),
    13: (8, 11, 12, 15, 17, 19, 21, 17),
    14: (8, 11, 12, 13, 14, 16, 20, 17),
    15: (8, 11, 12, 13, 14, 15, 16, 17),
}
# order, inclusive upper edge count, classes. Minimum degree two throughout.
GRAPH = (
    (5, 9, 10), (6, 13, 60), (7, 15, 471), (8, 17, 6024),
    (9, 19, 114993), (10, 21, 2949815), (11, 22, 52365623),
    (12, 16, 95809), (12, 20, 38467114),
)
# absent pairs, maximum degree of absence graph, price, classes, survivors
CUT = (
    (17,7,20,7646731,0), (16,7,21,2884844,0), (13,7,22,119301,0),
    (11,7,23,12711,0), (10,6,23,4129,32), (9,6,23,1389,263),
    (7,6,25,174,0), (6,6,25,68,11), (5,6,25,26,26),
    (4,6,27,11,0), (2,6,29,2,0),
)


def check(test, reason):
    if not test:
        raise ValueError(reason)


# Burnside with inclusion-exclusion on cycles of vertices of small degree.
# Use X larger than the total number of labelled graphs of any one order.
X = 1 << 67


def partitions(n, m=1):
    if n == 0:
        yield ()
    for i in range(m, n+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def z(p):
    return prod(a**k * factorial(k) for a, k in Counter(p).items())


def internal(a):
    # Number of pair orbits of size a and of size a/2.
    return [(a, (a-1)//2)] + ([(a//2, 1)] if a % 2 == 0 else [])


@cache
def fixed(free, limited):
    """Edge enumerator for a fixed permutation with marked-cycle degree caps."""
    if not limited:
        product = 1
        for i, a in enumerate(free):
            for size, n in internal(a):
                product *= (1 + X**size)**n
            for b in free[:i]:
                product *= (1 + X**lcm(a,b))**gcd(a,b)
        return product
    # Eliminate a marked cycle at a time. Group transitions with the same
    # unused degree at this cycle and same multiset of updated capacities.
    (a, room), *rest = limited
    states = {(room, ()): 1}
    choices = [(s,n,None,2) for s,n in internal(a)]
    choices += [(lcm(a,b),gcd(a,b),None,1) for b in free]
    choices += [(lcm(a,b),gcd(a,b),(b,c),1) for b,c in rest]
    for size, n, other, debit in choices:
        future = Counter()
        for (r, caps), vol in states.items():
            first = (size * debit) // a
            for count in range(n+1):
                if first*count > r:
                    break
                new = caps
                if other is not None:
                    b, cap = other
                    rem = cap - (size//b)*count
                    if rem < 0:
                        break
                    new = tuple(sorted(caps + ((b, rem),)))
                future[r-first*count, new] += vol * comb(n,count) * X**(size*count)
        states = future
    return sum(vol * fixed(free, caps) for (_,caps),vol in states.items())


@cache
def census(n, d):
    total = 0
    for m in range(n+1):
        for bad in partitions(m):
            limits = tuple((b,d-1) for b in bad)
            for free in partitions(n-m):
                factor = factorial(n)//(z(free)*z(bad))
                total += (-1)**len(bad) * factor * fixed(free, limits)
    total, rem = divmod(total, factorial(n))
    check(not rem and total >= 0, "Burnside division")
    out = []
    for _ in range(comb(n,2)+1):
        total, c = divmod(total, X)
        out.append(c)
    check(not total, "Burnside degree")
    return out


def batches():
    for q, high, size in GRAPH:
        x = census(q,2)
        check(sum(x[:q])==0 and sum(x[q:high+1])==size, (q,high))
    for absent, delta, _, size, _ in CUT:
        check(census(12,11-delta)[66-absent]==size, (absent,delta))
    print("Graph-class counts match all nine pair-graph and eleven cut batches.")


def graph6(word):
    n = ord(word[0])-63
    check(n in (9,10,12), word)
    bits = ''.join(f"{ord(c)-63:06b}" for c in word[1:])
    check(len(bits)==6*((comb(n,2)+5)//6) and '1' not in bits[comb(n,2):], word)
    return {(i,j) for j in range(n) for i in range(j)
            if bits[j*(j-1)//2+i] == '1'}


def split(edges, q):
    """Vertex 9 is isolated if q=9. Choose its opposite side."""
    for side in combinations(range(9),5):
        cut = {(i,j) for i,j in edges if (i in side)!=(j in side)}
        if q == 10:
            if len(edges)-len(cut)==20 and len(cut)<=1:
                return True
        elif any(all(i in cover or j in cover for i,j in cut)
                 for cover in combinations(range(10),2)):
            return True
    return False


PAIRS = list(combinations(range(12),2))
INDEX = {p:i for i,p in enumerate(PAIRS)}
INSIDE = [sum(1<<k for k,(i,j) in enumerate(PAIRS) if ((s>>i)^(s>>j))&1 == 0)
          for s in range(2048)]


def shadow(absent, t):
    """None fails a cut. () meets the baseline. Otherwise explain the deficit."""
    missed = sum(1<<INDEX[p] for p in absent)
    if any((inside & ~missed).bit_count()<t for inside in INSIDE):
        return None
    vertices = set(range(12))
    neighbours = [vertices - {i} for i in range(12)]
    for i,j in absent:
        neighbours[i].remove(j)
        neighbours[j].remove(i)
    degree = [len(a) for a in neighbours]
    check(min(degree)>=5, degree)
    p = (t-1)//2
    base = sum(W[p][q-5] for q in degree)
    if base >= 232:
        return ()
    check(p==11, "unexpected low sum")
    for u,A in enumerate(neighbours):
        if len(A) != 5:
            continue
        if any(j not in neighbours[i] for i,j in combinations(A,2)):
            return (base, "missing")
        V = {x for x in A if degree[x]==10}
        Y = {y for y in vertices-A-{u} if degree[y]==10 and V<=neighbours[y]}
        if base + min(len(V)-1,2*len(Y)) >= 232:
            return (base,len(V),len(Y))
    raise ValueError(f"unexplained price {base}")


LOW = {
    "K???????F_Xp": (231,2,3),
    "K???C@?G?_^_": (229,4,2),
    "K????A?O@?Zo": (231,"missing"),
}


def examples():
    for code, q, m in (("HQhTUh}",9,19), ("HQhTVh]",9,19),
                       ("IQhTQiiTO",10,20), ("IQhTQiitO",10,21)):
        e = graph6(code)
        check(len(e)==m and split(e,q), code)
    for code, goal in LOW.items():
        check(shadow(graph6(code),23)==goal, code)
    print("Four split examples and three low shadow examples agree.")


def canonical(absent):
    """An isomorphism-invariant code for checking the four small streams."""
    vs = [set() for _ in range(12)]
    for i,j in absent:
        vs[i].add(j)
        vs[j].add(i)

    def visit(groups):
        # Split each cell by its degrees into every current cell.
        while True:
            new = []
            for group in groups:
                buckets = {}
                for i in group:
                    key = tuple(len(vs[i]&c) for c in groups)
                    buckets.setdefault(key,set()).add(i)
                new.extend(buckets[k] for k in sorted(buckets))
            if len(new)==len(groups):
                break
            groups = new
        for pos,c in enumerate(groups):
            # If every pair in the cell consists of twins any order works.
            if any(vs[i]-{j} != vs[j]-{i} for i,j in combinations(c,2)):
                return min(visit(groups[:pos]+[{i},c-{i}]+groups[pos+1:]) for i in c)
        order = [v for c in groups for v in c]
        return tuple(order[j] in vs[order[i]] for i,j in PAIRS)

    return visit([set(range(12))])


def augmentations(edges):
    """Add an edge, pruning equivalent choices among interchangeable vertices."""
    adj = [set() for _ in range(12)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    cell = []
    for i in range(12):
        twin = next((j for j in range(i) if adj[i]-{j} == adj[j]-{i}), i)
        cell.append(twin)
    seen = set()
    for i,j in PAIRS:
        if j in adj[i] or len(adj[i]) >= 6 or len(adj[j]) >= 6:
            continue
        key = tuple(sorted((cell[i],cell[j])))
        if key in seen:
            continue
        seen.add(key)
        yield edges | {(i,j)}


def residual():
    got = Counter()
    table = {m:(d,t,size,left) for m,d,t,size,left in CUT if left}
    current = {():set()}
    for m in range(1,11):
        new = {}
        for old in current.values():
            for edges in augmentations(old):
                new[canonical(edges)] = edges
        current = new
        check(len(new)==census(12,5)[66-m], (m,len(new)))
        if m not in table:
            continue
        delta, t, count, left = table[m]
        ok = 0
        for edges in new.values():
            check(len(edges)==m and
                  max(Counter(v for pair in edges for v in pair).values())<=delta, m)
            outcome = shadow(edges,t)
            if outcome is not None:
                ok += 1
                if outcome:
                    got[outcome] += 1
        check((len(new),ok)==(count,left), (m,len(new),ok))
        print(f"Absent {m}, inequivalent {len(new)}, survivors {ok}")
    check(got==Counter(LOW.values()), "different low cases")


def degrees():
    """Enumerate all histograms by the seven separators among twenty positions."""
    counts = [0]*7
    bounds = [1000]*7
    for p,row in W.items():
        check(all(g+2*(p-11)>=w for g,w in zip(row,W[11])), "other endpoint")
    for bars in combinations(range(20),7):
        a = (-1,)+bars+(20,)
        hist = [a[i+1]-a[i]-1 for i in range(8)]
        total = sum((5+j)*k for j,k in enumerate(hist))
        if total%2 or total<104:
            continue
        e = total//2
        # The largest i degrees must sum to at most e + C(i,2).
        excess = maximum = i = 0
        for j in range(7,-1,-1):
            for _ in range(hist[j]):
                excess += 5+j-i
                maximum = max(maximum,excess)
                i += 1
        if maximum>e:
            continue
        for r in range(7):
            p = 11+r
            if e < 4*p+8:
                continue
            def permitted(q):
                d = 2*p+1-q//2
                return d<=30 and all(d<20+j or e-q>=b
                                     for j,b in enumerate((50,51,54,56)))
            if any(k and not permitted(5+j) for j,k in enumerate(hist)):
                continue
            counts[r] += 1
            base = sum(k*g for k,g in zip(hist,W[12 if p==12 else 11]))
            bounds[r] = min(bounds[r],base-(2*(24-p) if p>=13 else 0))
    check(counts==[14182,6102,1897,595,569,68,4], counts)
    check(bounds==[217,222,221,234,236,249,259], bounds)
    print("Order 13, histograms",*counts)
    print("Order 13, lower bounds",*bounds)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quick",action="store_true",help="skip regenerating the four small shadows")
    args = parser.parse_args()
    batches()
    examples()
    degrees()
    if not args.quick:
        residual()
