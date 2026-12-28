"""An alternate check of the integer certificate in STRICT-4zz7qr.md.
Reads only dual-data.txt. The five rows in FLOOR are the graph input.
"""
from functools import cache
from itertools import combinations as choose, combinations_with_replacement as multisets
from itertools import product
from math import comb, lcm, prod
from pathlib import Path


def check(ok, text):
    if not ok:
        raise ValueError(text)


FLOOR = {
    11: (10, 14, 16, 18, 19, 20, 23, 21),
    12: (8, 12, 14, 16, 18, 19, 22, 21),
    13: (8, 11, 12, 15, 17, 19, 21, 17),
    14: (8, 11, 12, 13, 14, 16, 20, 17),
    15: (8, 11, 12, 13, 14, 15, 16, 17),
}
BASE = ((0,1,2,4), (0,1,5,12), (0,1,8,9), (0,2,8,10), (0,3,8,11),
        (0,3,10,12), (0,3,9,13), (0,2,9,12), (0,1,10,11), (0,2,11,13),
        (0,1,7,13), (0,7,11,12), (7,8,9,12))


def supports():
    # Allow padding with zero-replacement rows up to m = 29.
    caps = [0] * 6
    tests = 0
    for b in range(10):
        for ell in range(b + 1):
            for s in range(29 - 3*b):
                for a in range(30 - b - s):
                    if 3*b + s + (a > 0) > 28:
                        continue
                    for k in range(int(a > 0), a + 1):
                        j = k if k < 2 else 1 + (k + 1)//2
                        if 3*ell + j > 28:
                            continue
                        tests += 1
                        c = min(3*k, (a+k)//2)
                        for i in range(6):
                            val = 348 + 4*b + (3+i)*ell + 2*s + c
                            caps[i] = max(caps[i], val)
    check(caps == [423, 430, 438, 446, 454, 462], 'upper bounds')
    for p in range(12, 30):
        check(p - 2*((p-2)//3) >= 6, 'tailored packing')
    delta = [(u - 26*n - 4)//2 for n, u in enumerate(caps, 13)]
    # For even n = 14,16 the resulting caps are 31,13.
    check(delta == [40, 31, 22, 13, 4, -5], 'support')
    print('support profiles', tests, 'upper bounds', *caps, 'excess', *delta[:5])
    return dict(enumerate(delta[:5], 13))


def designs():
    for block in BASE:
        for i in range(7):
            yield 14, tuple(x//7*7 + (x+i)%7 for x in block)
    for a, b, c, d in choose(range(16), 4):
        if a ^ b ^ c ^ d == 0:
            yield 16, (a, b, c, d)
    # Test the 30 base rows by their coordinates, then double.
    for block in choose(range(10), 4):
        if 9 in block:
            ok = all(sum(x) % 3 == 0 for x in zip(*(divmod(i, 3) for i in block[:3])))
        else:
            ok = any(len({((i//3-x)**2 + (i%3-y)**2) % 3 for i in block}) == 1
                     for x, y in product(range(3), repeat=2))
        if ok:
            for a, b, c in product(range(2), repeat=3):
                yield 20, tuple(2*i+bit for i, bit in zip(block, (a, b, c, a^b^c)))
    for i, j in choose(range(10), 2):
        yield 20, (2*i, 2*i+1, 2*j, 2*j+1)


def incidence(rows):
    faces = {n: set() for n in (14, 16, 20)}
    for n, block in rows:
        check(len(set(block)) == 4 and 0 <= min(block) and max(block) < n, 'block')
        for face in choose(sorted(block), 3):
            check(face not in faces[n], 'duplicate face')
            faces[n].add(face)
    for n, seen in faces.items():
        check(seen == set(choose(range(n), 3)), 'missing face')
    return [len(a)//4 for a in faces.values()]


def graph(p, q):
    if q == 0:
        return 0
    check(11 <= p <= 29 and 5 <= q <= 15, 'graph domain')
    return FLOOR[min(p, 15)][q-5] if q < 13 else q+1


@cache
def residual(p, q):
    costs = []
    for r in (0, *range(5, q - 1)):
        for lost in range(6):
            matched = q - 2 - r - lost
            if matched < 0 or matched % 2:
                continue
            j = matched//2
            if j > min(4, p-12) or lost > j+1:
                continue
            if (j == 1 and lost > 1) or (p == 12 and lost):
                continue
            costs.append(matched + graph(p-1-j, r))
    if not costs:
        return None
    least = graph(p, q)
    if (p, q) == (13, 8):
        check(all(g*(g+2) < 24*g-64 for g in range(least, 19)), 'order eight')
        least = 19
    return least, min(costs)


def shadow(h, i):
    def inside(r):
        return comb(r//2, 2) + comb(r-r//2, 2)
    t = 26 + 2*i
    if t > inside(h):
        return None
    e = next(m for m in range(comb(h, 2)+1) if m*inside(h) >= t*comb(h, 2))
    if h <= 13 and inside(h)-t <= 4:
        e = max(e, comb(h, 2) - inside(h) + t)
    if h == 13 and t == 30:
        e = max(e, 70)
    if h in (13, 14) and t >= 28:
        e = max(e, 2*t + h//2)
    for left in range(h-1, 0, -1):
        possible = inside(left) + max(0, 5-(left+1)//2) + 2*(h-left-1)
        if possible < t:
            return e, h-left-1
    return e, h


def read_prices(path):
    records = {}
    for line in path.read_text(encoding='ascii').splitlines():
        op, *raw = line.split()
        x = tuple(map(int, raw))
        if op == 'n':
            n, slope = x
            check(n not in records and slope >= 0, 'order')
            row, states, branches = [], {}, {}
            records[n] = slope, row, states, branches
        elif op == 'w':
            check(min(x) > 0, 'weight')
            row.extend(x)
        elif op == 'v':
            check(len(x) == 6 and min(x[3:]) >= 0 and x[:2] not in states, 'state')
            states[x[:2]] = x[2:]
        else:
            check(op == 'r' and len(x) >= 8 and len(x)%2 == 0, 'record')
            y, z = x[6:8]
            cuts = tuple(zip(x[8::2], x[9::2]))
            check(z >= 0 and (x[5] == 1 or not z), 'maximum charge')
            check(all(w >= 0 for k, w in cuts) and x[:6] not in branches, 'cut charge')
            branches[x[:6]] = y, z, cuts
    check(sorted(records) == list(range(13, 18)), 'orders')
    return records


def verify(n, delta, slope, row, states, branches):
    D = {13: 11, 14: 11, 15: 13, 16: 13, 17: 17}[n]
    degrees = range(2, n-2)
    check(len(row) == comb(n-3, 2), 'triangular prices')
    W = dict(zip(multisets(degrees, 2), row))
    den = prod(range(D-4, D+1))
    faces = 0
    for ds in multisets(degrees, 4):
        num = (D-1)*prod(max(0, D-i-v) for i, v in enumerate(reversed(ds)))
        check((den-num)*sum(W[pair] for pair in choose(ds, 2)) <= 600000*den,
              'face comparison')
        faces += 1

    @cache
    def lower(q, p):
        result = residual(p, q)
        if result is None:
            return None
        least, cut = result
        lo = 3 if p == 12 else 2
        # A ceiling on the computed lower bound only weakens it.
        ans = 10**10
        for g in range(least, comb(q, 2)+1):
            H = min(2*q-2, g-cut+1, g-q+4)
            if q*H < 4*g:
                continue
            hi = min(q-1, H-lo, g-q+1)
            for d in range((2*g+q-1)//q, hi+1):
                # Attained maximum d, with d neighbors and q-1-d nonneighbors.
                ma = min(d, H-d)
                mb = min(d, g-q+3-d)
                if ma < lo or (q-1 > d and mb < lo):
                    continue
                if d + d*ma + (q-1-d)*mb < 2*g:
                    continue
                poss = {d} | set(range(lo, ma+1))
                if q-1 > d:
                    poss.update(range(lo, mb+1))
                best = None
                factor = lcm(*poss)
                for m, flag in ((hi, 0), (d, 1)):
                    y, z, cuts = branches.get((q, g, lo, m, H, flag), (0, 0, ()))
                    shift = y*q + z*d - sum(w for k, w in cuts)*(g-q-1)
                    gain = {a: (factor//a)*(y + z*(a <= H-d)
                                          + 2*sum(w for k, w in cuts if k <= a))
                            for a in poss}
                    reduced = [(W[a, b] + sum(w for k, w in cuts if k <= b))*factor
                               - gain[a] - gain[b]
                               for a, b in multisets(sorted(poss), 2) if a+b <= H]
                    check(reduced, 'no degree pair')
                    amount = shift + (min(reduced)*g)//factor
                    best = amount if best is None else max(best, amount)
                ans = min(ans, best)
        return ans

    domain = {(h, i) for h, i in product(range(12, n), range(5))
              if shadow(h, i) is not None}
    check(set(states) == domain, 'vertex domain')
    costs = []
    pairs = bad = 0
    for (h, i), (a, b, c, k) in states.items():
        e, u = shadow(h, i)
        costs.append(a*h + b*2*e - c*(delta-i) - u*k + slope*i)
        for (j, p), (x, y, z, t) in states.items():
            for q in range(5, min(h, j)):
                cost = lower(q, 12+min(i, p))
                if cost is None:
                    continue
                pairs += 1
                pair = a + b*q - c*p - k*(q == 5) + x + y*q - z*i - t*(q == 5)
                bad = max(bad, pair-2*cost)
    correction = (bad+1)//2
    gap = n*(min(costs) - (n-1)*correction) - delta*slope - 1200000*29*D
    check(gap > 0, 'last comparison')
    return faces, pairs, correction, gap


def reject(reason, action, *args):
    try:
        action(*args)
    except ValueError as exc:
        check(str(exc) == reason, 'unexpected failure')
    else:
        raise ValueError('bad input accepted')


def main():
    delta = supports()
    blocks = list(designs())
    print('design sizes', *incidence(blocks))
    reject('duplicate face', incidence, blocks + blocks[:1])
    reject('missing face', incidence, blocks[1:])
    for q, p in product(range(5, 16), range(17, 30)):
        check(residual(p, q) == residual(16, q), 'truncated index')
    print('n quadruples ordered-comparisons correction margin')
    for n, data in read_prices(Path(__file__).with_name('dual-data.txt')).items():
        print(n, *verify(n, delta[n], *data))
        slope, row, states, branches = data
        for price, reason in ((10**7, 'face comparison'), (1, 'last comparison')):
            reject(reason, verify, n, delta[n], slope, [price]*len(row), states, branches)
    print('Rejected a duplicated block, a lost block and ten false price systems.')


if __name__ == '__main__':
    main()
