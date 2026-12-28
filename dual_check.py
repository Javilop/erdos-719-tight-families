"""Exact dual certificate for the last comparison, conditional on the written inputs."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path

UNIT = 100_000
# Section 31. These imported lower bounds, like the link reductions, are hypotheses.
G = ((10, 14, 16, 18, 19, 20, 23, 21),
     (8, 12, 14, 16, 18, 19, 22, 21),
     (8, 11, 12, 15, 17, 19, 21, 17),
     (8, 11, 12, 13, 14, 16, 20, 17),
     (8, 11, 12, 13, 14, 15, 16, 17))


def need(ok, what):
    if not ok:
        raise ValueError(what)


def read_data(txt):
    result = {}
    for line in txt.splitlines():
        code, *words = line.split()
        x = tuple(map(int, words))
        if code == 'n':
            n, slope = x
            need(13 <= n <= 17 and n not in result and slope >= 0, 'order')
            weights, lines, dual = {}, {}, {}
            result[n] = slope, weights, lines, dual
            a = 2
        elif code == 'w':
            need(a <= n - 3 and len(x) == n - 2 - a and min(x) > 0, 'weights')
            weights.update({(a, b): y for b, y in enumerate(x, start=a)})
            a += 1
        elif code == 'v':
            h, i, const, b, c, d = x
            need(min(b, c, d) >= 0 and (h, i) not in lines, 'vertex signs')
            lines[h, i] = const, b, c, d
        else:
            need(code == 'r' and len(x) >= 8 and len(x) % 2 == 0, 'line')
            key, y, z = x[:6], x[6], x[7]
            need(key not in dual and z >= 0 and (key[-1] == 1 or z == 0), 'branch')
            cuts = tuple(zip(x[8::2], x[9::2]))
            need(all(v >= 0 for k, v in cuts), 'cut sign')
            dual[key] = y, z, cuts
    need(sorted(result) == list(range(13, 18)), 'orders')
    return result


def graph(p, q):
    if not q:
        return 0
    need(p >= 11 and 5 <= q <= 15, 'graph domain')
    return G[min(p - 11, 4)][q - 5] if q <= 12 else q + 1


def constraints(p, q):
    # Sections 29-31. Calculate the lower bound on edges remaining off two ends.
    choices = []
    for j in range(min(p - 12, 4) + 1):
        for r in range(q - 1 - 2 * j):
            loss = q - 2 - 2 * j - r
            if (r == 0 or r >= 5) and loss <= (0 if p == 12 else 1 if j == 1 else j + 1):
                choices.append(2 * j + graph(p - 1 - j, r))
    if not choices:
        return None
    least = graph(p, q)
    if (p, q) == (13, 8):
        while least < 19:
            need(least * (least + 2) < 24 * least - 64, 'isolate bound')
            least += 1
    return (3 if p == 12 else 2), least, min(choices)


def internal(h):
    return (h - 1) ** 2 // 4


def shadow(h, i):
    t = 26 + 2 * i
    total = comb(h, 2)
    if t > internal(h):
        return None
    e = (t * total + internal(h) - 1) // internal(h)
    if h == 12 or (h == 13 and t >= 32):
        e = max(e, total - internal(h) + t)
    if (h, t) == (13, 30):
        e = max(e, 70)
    if h in (13, 14) and t >= 28:
        e = max(e, 2 * t + h // 2)
    for k in range(1, h):
        if internal(h-k) + max(0, 5 - (h-k+1)//2) + 2*(k-1) < t:
            return e, k - 1
    return e, h


def verify(n, slope, weights, lines, dual, verbose=True):
    D = (11, 11, 13, 13, 17)[n - 13]
    excess = 40 - 9 * (n - 13)
    # Section 33 uses decreasing degrees. Indices start at 1.
    quads = 0
    for ds in combinations_with_replacement(range(2, n - 2), 4):
        avoid = Fraction(D - 1, D)
        for k, a in enumerate(reversed(ds), 1):
            avoid *= Fraction(max(0, D - k - a + 1), D - k)
        need(sum(weights[e] for e in combinations(ds, 2)) * (1 - avoid)
             <= 6 * UNIT, 'face prices')
        quads += 1

    # A finite ceiling can only weaken lower bounds. Empty branches are vacuous.
    limit = 1000 * UNIT
    used = set()

    @lru_cache(None)
    def bound(q, g, lo, m, H, exact):
        # If exact=1, m is an attained maximum. Otherwise it is only a cap.
        other = m
        if exact:
            other = min(m, H - m if m == q - 1 else max(H, g - q + 3) - m)
            if other < lo or m + (q - 1) * other < 2 * g:
                return limit
            if m * (H - m) + (q - m) * m < 2 * g:
                return limit
        key = (q, g, lo, m, H, exact)
        used.add(key)
        y, z, cuts = dual.get(key, (0, 0, ()))
        price = limit
        for a, b in combinations_with_replacement(range(lo, m + 1), 2):
            if a + b > H or a > other or (b > other and b != m):
                continue
            # Multiply by ab before subtracting the variable charges.
            r = (a + b) * y
            r += z * (b * (a <= H-m) + a * (b <= H-m))
            for k, w in cuts:
                r += w * (2*b*(a >= k) + 2*a*(b >= k) - a*b*(b >= k))
            price = min(price, weights[a, b] + (-r) // (a*b))
        return g * price + q*y + m*z - (g-q-1) * sum(v for k, v in cuts)

    @lru_cache(None)
    def lower(q, lo, least, residual):
        best = limit
        for g in range(least, comb(q, 2) + 1):
            H = min(2*q-2, g+1-residual, g-q+4)
            m = min(q-1, H-lo, g-q+1)
            if 4*g > H*q or 2*g > m*q:
                continue
            whole = bound(q, g, lo, m, H, 0)
            cases = min(bound(q, g, lo, r, H, 1)
                        for r in range((2*g+q-1)//q, m + 1))
            best = min(best, max(whole, cases))
        return best

    states = {(h, i): shadow(h, i) for h, i in product(range(12, n), range(5))
              if shadow(h, i) is not None}
    need(set(lines) == set(states), 'vertex cases')
    intercept = limit
    for (h, i), (e, k) in states.items():
        a, b, c, d = lines[h, i]
        intercept = min(intercept, h*a + 2*e*b - (excess-i)*c - k*d + slope*i)
    slack = limit
    pairs = 0
    for (h, i), (k, j) in combinations_with_replacement(states, 2):
        a, b, c, d = lines[h, i]
        x, y, z, w = lines[k, j]
        for q in range(5, min(h, k)):
            test = constraints(12 + min(i, j), q)
            if test is None:
                continue
            cost = a + x + (b+y)*q - c*j - z*i - (d+w)*(q == 5)
            slack = min(slack, 2*lower(q, *test) - cost)
            pairs += 1
    # Subtract the same correction per directed incidence. b,c,d stay fixed.
    correction = max(0, (-slack + 1)//2)
    margin = n*(intercept - (n-1)*correction) - slope*excess - 12*D*29*UNIT
    if verbose:
        need(set(dual) <= used, 'unused row')
        print(n, quads, pairs, correction, margin)
    need(margin > 0, 'total comparison')
    return margin


def main():
    data = read_data(Path(__file__).with_name('dual-data.txt').read_text(encoding='ascii'))
    for q, p in product(range(5, 16), range(17, 30)):
        need(constraints(p, q) == constraints(16, q), 'truncated index')
    print('n quadruples pairs correction margin')
    for n, args in data.items():
        verify(n, *args)
        slope, weights, lines, dual = args
        for price, error in [(100 * UNIT, 'face prices'), (1, 'total comparison')]:
            try:
                verify(n, slope, dict.fromkeys(weights, price), lines, dual, False)
            except ValueError as exc:
                need(str(exc) == error, 'wrong control')
            else:
                raise ValueError('bad prices passed')
    print('Negative controls: inflated and depleted prices both rejected at all orders.')


if __name__ == '__main__':
    main()
