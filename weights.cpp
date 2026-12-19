// Second verification of Sections 31-37. The integer tables are transcribed
// from the paper. Enumerate nonincreasing degree lists directly, without
// prefix price bounds, and test the cheapest possible neighbours.
// Requires a C++20 compiler supporting 128-bit integer arithmetic.
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <stdexcept>
#include <string>

using namespace std;
using Z = __int128;
struct Q {
  Z a, b;
};
// F_D for a sorted tuple. The denominator before cancellation is at most
// 17*16*15*14*13. Thus even 100000 times the product of four
// denominators fits in 128 signed bits.
Q f(int D, int a, int b, int c, int d) { // descending
  Z t = D, u = D - 1;
  int i = 0;
  for (int x : {a, b, c, d}) {
    ++i;
    t *= D - i;
    u *= max(0, D - i + 1 - x);
  }
  return {t, t - u};
}
Q phi(int D, int a, int b, int m) {
  a = max(a, m);
  b = max(b, m);
  Q u = f(D, b, a, a, a), v = f(D, a, a, a, a);
  return {2 * u.a * v.b - v.a * u.b, u.b * v.b};
}
int W[18][18];
// In order D=11,13,17, with five packing number rows for each D.
int goals[15][11] = {
    {0, 0, 2145, 2720, 2755, 2970, 3040, 3110},
    {1050, 0, 1825, 1970, 2250, 2245, 2685, 2875},
    {1050, 1300, 1415, 1535, 1655, 2025, 2480, 2450},
    {1050, 1300, 1415, 1535, 1655, 1775, 1895, 2015},
    {1050, 1300, 1415, 1535, 1655, 1775, 1895, 2015},
    {0, 0, 2245, 2800, 2885, 3115, 3195, 3195, 3150, 2900},
    {1185, 0, 1965, 2085, 2420, 2450, 2850, 3025, 3065, 2900},
    {1185, 1445, 1565, 1695, 1830, 2225, 2660, 2595, 2620, 2675},
    {1185, 1445, 1565, 1695, 1830, 1965, 2095, 2230, 2500, 2555},
    {1185, 1445, 1565, 1695, 1830, 1965, 2095, 2230, 2330, 2475},
    {0, 0, 2530, 3075, 3250, 3395, 3395, 3395, 2800, 2800, 2800},
    {1265, 0, 2300, 2400, 2795, 2855, 3290, 3395, 2800, 2800, 2800},
    {1265, 1740, 1745, 1890, 2035, 2515, 3060, 3085, 2800, 2800, 2800},
    {1265, 1740, 1745, 1890, 2035, 2180, 2325, 2470, 2695, 2695, 2800},
    {1265, 1740, 1745, 1890, 2035, 2180, 2325, 2470, 2375, 2535, 2695}};
// Input w_p(q) from Section 31.
int table[5][8] = {{10, 14, 16, 18, 19, 20, 23, 21},
                   {8, 12, 14, 16, 18, 19, 22, 21},
                   {8, 11, 12, 15, 17, 19, 21, 17},
                   {8, 11, 12, 13, 14, 16, 20, 17},
                   {8, 11, 12, 13, 14, 15, 16, 17}};
int need(int p, int q) {
  assert(p >= 11 && (q > 4 || !q));
  return q == 0 ? 0 : q > 12 ? q + 1 : table[min(p, 15) - 11][q - 5];
}
// Lower bound on surviving edges. b is the size of the second
// matching, s the residual order and i the number of isolates.
int c(int p, int q) {
  int ans = 10000;
  for (int b = 0; b <= min(4, p - 12); b++)
    for (int s = 0; s <= q - 2; s++) {
      int i = q - 2 * b - 2 - s;
      if ((s == 0 || s >= 5) && i >= 0 &&
          i <= (p == 12  ? 0
                : b == 1 ? 1
                         : b + 1))
        ans = min(ans, 2 * b + need(p - b - 1, s));
    }
  return ans;
}
int q, dd[16], D, mins, tt[5], thresh[5], lim[5];
long long packed = 0, priced = 0;
// Fixed degree sequence. Apply the internal edge test and compute
// a lower bound for twice the total price, in units of 1/100000.
int testone(int g, int h) {
  int internal = 0, sd = 0;
  for (int a = 0; a < q; a++) {
    int x = dd[a];
    sd += x;
    for (int b = 0; b < a; b++)
      internal += x + dd[b] <= h;
    if (sd > g + internal - max(q - 2 * (a + 1) + 1, 0))
      return 1000000000;
  }
  int sum = 0;
  for (int i = 0; i < q; i++) {
    int x = dd[i], n = 0, costs[16];
    for (int j = 0; j < q; j++)
      if (i != j && dd[j] + x <= h)
        costs[n++] = W[x][dd[j]];
    if (n < x)
      return 1000000000;
    sort(costs, costs + n);
    for (int a = 0; a < x; a++)
      sum += costs[a];
  }
  priced++;
  return sum;
}
// d[0..r) (here dd) is the prefix already chosen. The budget limits
// the total remaining degree. Lists above it pass even at the cheapest
// price per edge. A full list may be tested for several different p.
void sweep(int r, int cap, int budget, int sd, int ss) {
  if (budget < 2 * (q - r))
    return;
  if (r < q) {
    for (int x = 2; x <= cap; x++) {
      dd[r] = x;
      sweep(r + 1, x, budget - x, sd + x, ss + x * x);
    }
    return;
  }
  if (sd % 2)
    return;
  ++packed;
  int g = sd / 2;
  int front = 0;
  for (int i = 1; i <= q; i++) {
    front += dd[i - 1];
    int mx = i * (i - 1);
    for (int j = i; j < q; j++)
      mx += min(i, dd[j]);
    if (front > mx)
      return;
  }
  int last = -1, score = 0;
  for (int k = 0; k < 5; k++) {
    if (tt[k] == 0 || g < thresh[k] || mins * g >= tt[k])
      continue;
    int h = min(2 * q - 2, g + 1 - lim[k]);
    if (ss > g * h)
      continue;
    if (last != h) {
      score = testone(g, h);
      last = h;
    }
    if (score < 2 * tt[k]) {
      throw runtime_error("degree list below target for D=" + to_string(D) +
                          ", q=" + to_string(q) + ", p=" + to_string(k + 12));
    }
  }
}
void run() {
  int row = 0;
  for (int d : {11, 13, 17}) {
    D = d;
    int nc = 0;
    mins = 9999999;
    for (int i = 2; i <= D; i++)
      for (int j = i; j <= D; j++) {
        Q a = phi(D, i, j, 3), b = phi(D, i, j, 4);
        int w = D == 17 ? (100000 * b.a / b.b)
                        : (25000 * (3 * a.a * b.b + b.a * a.b) / (a.b * b.b));
        assert(w > 0);
        W[i][j] = W[j][i] = w;
        mins = min(mins, w);
      }
    for (int i = 2; i <= D; i++)
      for (int j = 2; j <= i; j++)
        for (int k = 2; k <= j; k++)
          for (int l = 2; l <= k; l++) {
            Q y = f(D, i, j, k, l);
            int gross =
                W[i][j] + W[i][k] + W[i][l] + W[j][k] + W[j][l] + W[k][l];
            assert(gross * y.b <= 600000 * y.a);
            nc++;
          }
    cout << "D=" << d << " min=" << mins << " tuples=" << nc << endl;
    for (q = 5; q <= min(d + 1, 15); q++) {
      int maxe = 0;
      for (int p = 12; p <= 29; p++) {
        int i = min(4, p - 12);
        tt[i] = goals[row + i][q - 5] * 1000;
        maxe = max(maxe, (tt[i] - 1) / mins);
        int a = c(p, q);
        assert((a == 10000) == (!tt[i]));
        if (p > 16) {
          assert(a == lim[i]);
          continue;
        }
        lim[i] = a;
        thresh[i] = need(p, q);
        if (p == 13 && q == 8)
          thresh[i] = max(thresh[i], 19);
      }
      packed = priced = 0;
      sweep(0, q - 1, 2 * maxe, 0, 0);
      cout << "q=" << q << " tuples=" << packed
           << " with neighbor weight=" << priced << endl;
    }
    row += 5;
  }
  cout << "All endpoint degree tables checked." << endl;
}
int main(int argc, char **argv) {
  if (argc == 1) {
    run();
    return 0;
  }
  if (argc != 2 || string(argv[1]) != "--negative")
    return 2;
  // Raise one finite target to an invalid bound. Check the precise cause
  // of rejection rather than accepting an unrelated error.
  goals[0][2] = 2500;
  try {
    run();
  } catch (const runtime_error &e) {
    if (string(e.what()) != "degree list below target for D=11, q=7, p=12")
      throw;
    cout << "Rejected altered target at D=11, q=7, p=12." << endl;
    return 0;
  }
  return 1;
}
