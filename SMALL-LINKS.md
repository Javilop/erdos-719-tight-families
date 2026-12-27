# Small links in the hereditary equality argument

Javi Lopez · Erdős 719 · 4zz7qr · 28 December 2026

This note proves [SL in the hereditary reduction](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/HEREDITARY-EQUALITY.md#L31-L40), the local implication used in [§25 of *Tight families of four-sets and the bound through twenty-nine*](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/paper.tex#L903-L923). It gives the exact finite checks and the deductions from them. It follows [Javi Lopez, *Conflicts of private replacements and twenty-three four-sets*, §§8–13](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/paper.tex#L295-L490) (T) and [the fourteen-point paper, §§4–5](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.tex#L187-L283) (H). The cited T source and the batch programs agree at revisions `3238a9e` and `1cdd297`.

## Statement and dependency

Let $F$ be any finite family of distinct four-sets on $n\in\{12,13,14\}$ active points, meaning the union of its members. For each point $v$, let $L_v$ consist of the triples obtained by removing $v$ from the members containing it. In a triple family a packing repeats no pair, $\nu$ is maximum packing size and $\tau$ is minimum pair-cover size. Assume the following.

* At every active $v$, $p_v=\nu(L_v)\ge11$ and $\tau(L_v\setminus P)\ge2p_v+1$ for **every** maximum packing $P$ of $L_v$. Delete just the packed triples.
* For every active pair $uv$, the graph $G_{uv}$ with edges $xy$ such that $\{u,v,x,y\}\in F$ has no **reduction**. A reduction is a matching of $j>0$ edges and at most $j$ vertices meeting every other edge incident to its ends.
* At $n=14$ assume $\sum_v(p_v-11)\le13$.

**Conclusion.** Each link has at least **78 triples** on eleven or twelve active points and **73 triples** on thirteen. This implies [`SmallLinks`](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/formal/HereditaryEnd.lean#L14-L25), which only asks for 73 throughout ambient order 14. [`NoReduction`](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/formal/HereditaryPairs.lean#L13-L18) uses singleton covers of the other incident edges, exactly the graph condition. The [excess](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/formal/HereditaryProfile.lean#L27) uses ordinary nonnegative differences here. No global four-set theorem or minimality assumption on $F$ enters this proof.

The one earlier result on triples we need is [*Packing nine triples and nineteen four-sets*, Theorem 1](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/nine.tex#L61-L71). For **any** triple family $U$ with $\nu(U)\le9$, it gives $\tau(U)\le2\nu(U)$ on the whole family. Its [separate finite checks](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/VERIFICATION-GUIDE-xhqdnr.md#L51-L62) are upstream of this note. The twenty graph batches below concern SL itself.

## 1. From the deletion hypothesis to graph tests

Fix $v$ and write $L=L_v$, $p=p_v$, $s=|\bigcup L|$, $t=\tau(L)\ge2p+1$. Its shadow $Q$ is the graph of used pairs. Write $e=|E(Q)|$, $q_u=\deg_Q(u)$ and $g_u=|E(G_{uv})|$. The active vertices of $G_{uv}$ are the neighbors of $u$ in $Q$. Thus

$$
 \sum_u q_u=2e,\qquad \sum_u g_u=3|L|.
$$

Internal pairs of $Q$ in any bipartition cover $L$, since every triple has two points on one side. A balanced split on at most ten points uses at most 20 pairs, so $s\ge11$. On $11,12,13$ points the analogous budgets $25,30,36$ give $p\le12,14,17$, respectively.

A leaf gives a reduction using its edge and opposite endpoint. On three active vertices minimum degree two gives a triangle, with a one-edge reduction. On four the complement is a matching, so take a perfect matching of the graph and pay both endpoints of one of its edges. Thus every pair graph has minimum degree at least two on its active vertices and $q_u\ge5$.

**Second test** ([T §8](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.tex#L305-L324)). Put $k=p-9$. For a maximal matching $J$ in $G=G_{uv}$ of size $h\ge k-1$, suppose $G\setminus J$ has a vertex cover of size at most $h+2$. Then $G\setminus J$ has no reduction of size $j\ge k$. Here $G\setminus J$ removes only the edges of $J$. A maximal matching is one to which no edge can be added.

* Lift the edges $xy$ of $J$ to triples $uxy$ of $L$. Pay each pair $xy$ and pair $u$ with every cover vertex. This covers the lifted triples and all triples sharing a pair with them. A contact avoiding $u$ contains $xy$. A contact through $u$ uses either a matched or a covered edge. The lifts form a packing because the matched edges are disjoint. Any packing of untouched triples combines with the lifts. If the lifts cannot extend to a maximum, the untouched part packs at most $p-h-1\le9$. The earlier theorem would give $t\le h+(h+2)+2(p-h-1)=2p$.
* Otherwise delete a maximum packing $P$ extending the lifts. By maximality of $J$, no further triple through $u$ can be in $P$. The graph at $u$ is now exactly $G\setminus J$. A reduction there of size $j\ge k$ covers its lifted triples and all their contacts in $L\setminus P$ for at most $2j$ pairs by the same construction. The untouched part packs at most $p-j\le9$, since its packing combines with the $j$ new lifts in $L$. Hence $\tau(L\setminus P)\le 2p$, again impossible.

The two matchings can share vertices. The same test applies to the **same graph** $G_{vu}=G_{uv}$ using $p_u$ instead of $p_v$.

## 2. Nine batches of pair graphs

The [graph table of T](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.tex#L326-L363) gives $g_u\ge w_p(q_u)$.

| $p$ / $q$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 10 | 14 | 16 | 18 | 19 | 20 | 23 | 21 |
| 12 | 8 | 12 | 14 | 16 | 18 | 19 | 22 | 21 |
| 13 | 8 | 11 | 12 | 15 | 17 | 19 | 21 | 17 |
| 14 | 8 | 11 | 12 | 13 | 14 | 16 | 20 | 17 |
| $\ge15$ | 8 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |

Generate simple graphs up to isomorphism by `geng -q -d2 q low:high`, with inclusive edge range and no connectedness filter. The [T driver](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/ci/graphs.py#L13-L19) and [T output](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/graphs.txt) give the first eight rows. The last is the minimum-degree-two batch of [H](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/ci/graphs.py#L13-L19) in [its output](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/graphs.txt).

| Source | $q$ | Edges | Classes | Structural cases |
|---|---:|---:|---:|---:|
| T | 5 | 5–9 | 10 | 0 |
| T | 6 | 6–13 | 60 | 0 |
| T | 7 | 7–15 | 471 | 0 |
| T | 8 | 8–17 | 6,024 | 0 |
| T | 9 | 9–19 | 114,993 | 2 |
| T | 10 | 10–21 | 2,949,815 | 2 |
| T | 11 | 11–22 | 52,365,623 | 0 |
| T | 12 | 12–16 | 95,809 | 0 |
| H | 12 | 12–20 | 38,467,114 | 0 |

The eight T batches total 55,532,805 classes. Minimum degree two gives at least $q$ edges. Through order eleven the ranges include every violation and both extra tests below. At order twelve T gives the floor 17. H supplies the two entries 21 for $p=11,12$. Its range overlaps T. The additional H batch at minimum degree three with 21–23 edges concerns $p=10$ and is unnecessary here.

**Reading a certificate.** [T](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/src/certificate.hpp#L33-L111) and [H](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/src/certificate.hpp#L33-L109) check disjoint two-vertex masks within each matching, membership and cover incidences on the original graph6 line. With $h=0$ the second matching gives an ordinary reduction. Below the bottom row T requires just such a witness. Otherwise, when a numerical lower bound fails, T tries the largest $k\in\{2,3,4,5\}$ whose row $p=k+9$ fails. A witness with $h>0$ verifies the second test's forbidden configuration. Every edge outside $J$ meets both its endpoint set and its cover, proving maximality and the cover condition. The requirements $h\ge k-1,\ j\ge k$ also suffice for smaller $k$. At order twelve H requires an ordinary reduction below 15 edges and uses $k=3$ through 20 thereafter.

An ordinary reduction may also discharge a positive demand. The printed `k` columns count **attempts**, and the structural column is included in those counts. T also requests $k=2$ for the two structural tests even if no bound fails. The [only special exits](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/src/verify.cpp#L93-L123) are at $p=11$.

* At $q=9,g_u=19$, adjoining an isolate gives a $5+5$ split whose crossing edges are met by two vertices.
* At $q=10,g_u=20$ or $21$, both sides of a $5+5$ split are cliques, since the internal degree sum is 40. At most one bridge remains.

Both exits respect the numerical floor. The four special records are included in the stated class counts. All other records must pass a witness check or the [run fails](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/src/verify.cpp#L153-L191).

## 3. Eleven active points

[Source](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.tex#L365-L381). Three absent pairs would fit in the side of size six of a $5+6$ split, leaving at most $25-3=22$ internal pairs. Thus $e\ge53$ and $8\le q_u\le10$.

If $p=12$ every pair has at least five completions to a triple. Otherwise put it with all its completions in the six-side and omit the pair from the 25 internal pairs. Every triple containing it still has another internal pair, contradicting $t\ge25$. Hence $3|L|\ge5\binom{11}{2}$.

If $p=11$, either special exit in part 2 would yield a split of the ten points other than $u$ with at most two vertices meeting all crossing edges of $G_{uv}$. The 20 internal pairs cover triples avoiding $u$ and triples $uxy$ with $x,y$ on the same side. When $q_u=9$, the one unused point among the ten serves as the isolate. Pairing $u$ with the two covering vertices finishes for at most 22, impossible. The table therefore strengthens to $g_u\ge2q_u+2$ throughout. This gives $3|L|\ge4e+22\ge234$.

## 4. Eleven batches of absent pairs on twelve points

For a twelve-vertex graph, write $m$ for the number of absent pairs, $\Delta$ for the allowed maximum degree of the absence graph and $d$ for the required number of present internal edges on every cut. Generate the **absent** graph with `geng -q -DΔ 12 m:m`. A side of size $r$ disproves the requirement when it leaves at least $66-r(12-r)+1-d$ absent pairs internal.

The [driver](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/ci/cuts.py#L14-L77), [cut checker](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/src/cuts.cpp#L24-L92) and [output](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/cuts.txt) give the following 10,669,386 records. Fixing the last point on one side permits $2^{11}$ cuts. The checker recounts a rejecting cut on the original input. Python checks all cuts of every survivor and evaluates the sum of graph prices.

| $m$ | $\Delta$ | $d$ | Classes | Survivors | Consequence |
|---:|---:|---:|---:|---:|---|
| 17 | 7 | 20 | 7,646,731 | 0 | $e\ge50$ |
| 16 | 7 | 21 | 2,884,844 | 0 | $e\ge51$ |
| 13 | 7 | 22 | 119,301 | 0 | $e\ge54$ |
| 11 | 7 | 23 | 12,711 | 0 | $e\ge56$ |
| 10 | 6 | 23 | 4,129 | 32 | Two sums below 232 |
| 9 | 6 | 23 | 1,389 | 263 | One sum below 232 |
| 7 | 6 | 25 | 174 | 0 | $e\ge60$ |
| 6 | 6 | 25 | 68 | 11 | Minimum 232 |
| 5 | 6 | 25 | 26 | 26 | Minimum 234 |
| 4 | 6 | 27 | 11 | 0 | $e\ge63$ |
| 2 | 6 | 29 | 2 | 0 | $e\ge65$ |

Here $e$ denotes the present edge count of the graph under test. A zero-survivor row excludes **at least** $m$ absent pairs under its degree and cut conditions. Keeping only $m$ absences preserves the maximum degree bound and can only increase the present internal counts. Thus $e\ge67-m$. The first four rows allow present minimum degree four, needed after a deletion in part 6. The others require minimum degree five.

## 5. Twelve active points

Apply part 4 to $Q$ at $d=2p+1$. We show $3|L|\ge232$, sufficient since $3|L|$ is a multiple of three. [T §§11–12](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.tex#L403-L454) use the following cases.

* At $p=14$ there is at most one absence. At least ten degrees are 11 and the others at least 10. Thus $\sum g_u\ge10\cdot20+2\cdot16=232$.
* At $p=13$ there are at most three absences. For $8\le q\le11$ the table gives $w_{13}(q)\ge2q-1$, so $\sum g_u\ge4e-12\ge240$.
* At $p=12$ there are at most six absences. With at most four, $7\le q_u\le11$ and $w_{12}(q_u)\ge2q_u-1$, giving $4e-12\ge236$. The two remaining rows $m=5,6$ already give 232 or more.
* At $p=11$ there are at most ten absences. With at most eight, $\sum g_u\ge4e\ge232$. For $m=9,10$, only three surviving shadows have $\sum w_{11}(q_u)<232$.

Here are those three graphs up to relabelling. Start from a complete graph on $0,\ldots,11$ and take $u=11$. Delete all $ub$ with $b\in B$, together with the other pairs indicated. Thus $A=N_Q(u)$ has size five.

| Base sum | $B$ | Other absent pairs |
|---:|---|---|
| 231 | $0,1,3,4,5,6$ | $(0,8),(1,9),(2,10)$ |
| 229 | $0,1,2,3,4,5$ | $(0,7),(1,8),(2,9),(3,10)$ |
| 231 | $0,1,4,5,6,10$ | $(0,10),(1,10),(2,10),(3,10)$ |

As $w_{11}(5)=10$, $G_{uv}$ is complete on $A$. Every edge in it belongs to $Q$, excluding the first row since $2,10\in A$ are nonadjacent. In the other two cases let $V$ be the degree-ten vertices of $A$ and $Y$ the degree-ten vertices of $B$ adjacent in $Q$ to all of $V$. The sizes $(|V|,|Y|)$ are $(4,2)$ and $(2,3)$.

Call $x\in V$ tight if $g_x=20$. If at most one is tight, the base sum gains at least $|V|-1$. Otherwise fix two tight points. At each such $x$, $G_{xv}$ consists of two disjoint five-cliques by part 2. One is $\{u\}\cup(A\setminus\{x\})$, since all four edges from $u$ to these other points occur. The other lies in $B$. Since each $y\in Y$ is adjacent in $Q$ to $x$, it lies in that second clique. Thus in $G_{yv}$ the neighbors of $x$ are precisely four points of $B\setminus\{y\}$, by reading the same triples $xyz$ of $L$.

If $g_y\le21$, then $G_{yv}$ consists of two five-cliques with at most one bridge by part 2. The two tight points cannot be in the same clique, as their neighbors just described exclude one another. In different cliques each needs at least three neighbors in its own clique from the same five-point pool $B\setminus\{y\}$, impossible. Thus $g_y\ge22$. Either way the gain is at least $\min(|V|-1,2|Y|)$, respectively 3 and 1. Both sums reach 232.

## 6. Thirteen active points

Here $n=14$ and the link uses all other points. We give all filters in the [degree comparison](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.tex#L456-L490).

**Edge count.** The shadow has a matching of size six ([H, Lemma 5](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.tex#L257-L283)). Otherwise take a maximum matching of size $a\le5$. Its $b=13-2a\ge3$ unmatched vertices are independent. A matched edge receives at most $b$ edges from them. If both endpoints have such neighbors there can only be one common neighbor and no others, by augmentation. Minimum degree five gives $5b\le ab$, forcing $a=5$ and equality. Each matched edge then has one endpoint joined to all unmatched vertices, the other to none. These latter endpoints are independent. If two were adjacent, replace their two matching edges by the edge joining them and edges from their former mates to two distinct unmatched points. The former five points thus cover the shadow. Every triple uses at least two of them, so ten pairs cover the link, contradicting $t\ge23$. Now split six disjoint edges across a cut by independent fair orientations and place the last point fairly. Each other edge is internal with probability $1/2$. Consequently $e\ge2t+6\ge4p+8$.

**Deleting a point.** On removing a point of degree $q$ from $Q$, the remaining twelve-vertex graph has minimum degree at least four and $e-q$ edges. Inserting the point on the cheaper side adds at most $\lfloor q/2\rfloor$ internal edges. Hence every cut in the smaller graph leaves at least $d=2p+1-\lfloor q/2\rfloor$ internal edges. We need $d\le30$ by a balanced cut. For $d\ge20$ require $e-q\ge 50,51,54,56$ at $d=20,21,22,\ge23$, respectively, by part 4.

**The opposite endpoint.** At $p=11,12$ use the corresponding price row. At $p\ge13$, applying part 2 with $u$ as the center gives

$$
 g_u\ge w_{p_u}(q_u)\ge w_{11}(q_u)-2(p_u-11).
$$

The second inequality holds column by column, with the bottom row sufficient for every $p_u\ge15$. Since $v$ itself spends $p-11$ of the allowed 13 units, the total deduction over the other points is at most $2(24-p)$.

**Integer check.** Enumerate the $\binom{20}{7}=77520$ nondecreasing lists of thirteen degrees between 5 and 12. Require even sum $2e$, the edge and deletion bounds above, and sum of the largest $i$ degrees at most $e+\binom{i}{2}$ for every $i$, since only pairs within that group can count twice. Minimize the corresponding sum of prices with the indicated deduction. Some surviving lists may fail to be graphical, which can only lower this minimum. The [calculation](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/ci/prices.py#L51-L83) gives [these counts and minima](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/prices.txt#L3-L4).

| $p$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lists | 14,182 | 6,102 | 1,897 | 595 | 569 | 68 | 4 |
| Lower bound on $\sum g_u$ | 217 | 222 | 221 | 234 | 236 | 249 | 259 |

Thus $3|L|\ge217$ on thirteen points, giving **73 triples**. Parts 3 and 5 give **78 triples** on eleven and twelve points by rounding $234/3$ and $232/3$ upwards. This proves SL.

## Replay and limits of the checks

**Quick check.** Run `python3 -B sl_check.py` with Python 3.10+ and the standard library. The [companion](sl_check.py) checks all twenty expected class counts without a graph generator, verifies the indicated properties of seven examples and recomputes part 6 by degree multiplicities. It also generates all four small residual batches of part 4 without nauty. Pass `--quick` to omit only that regeneration.

* For the class counts use Burnside's lemma. In a graph fixed by a permutation, degrees are constant on each cycle. Give every edge a factor $X$. To impose minimum degree $\delta$, apply inclusion-exclusion on cycles marked to have degree at most $\delta-1$. For unmarked and marked cycle partitions $\lambda,\mu$ use sign $(-1)^{\ell(\mu)}$ and multiplicity $n!/(z_\lambda z_\mu)$, where $z_\lambda=\prod_a a^{m_a}m_a!$ and $m_a$ counts parts of size $a$. Inside an $a$-cycle the pair orbits by distance have size $a$, except the antipodal orbit of size $a/2$ for even $a$. Between distinct cycles of lengths $a,b$ there are $\gcd(a,b)$ orbits of size $\operatorname{lcm}(a,b)$. Choose whole orbits, counting incidences against the marked degree limits. A chosen orbit of size $r$ costs $r/a$ at each vertex of an incident cycle of length $a$, or $2r/a$ for an internal orbit. Divide the weighted sum by $n!$. Evaluation at $2^{67}$ recovers all coefficients by digits since the final counts are bounded by $2^{66}$. For absence graphs count the complements.
* For the small residual batches, successively adjoin edges at maximum degree six. Refine ordered vertex classes by counts of neighbors in each class. If permutations inside a class can change adjacency, individualize each possible first vertex of the first such class in turn and minimize the resulting adjacency string. Otherwise any order inside the classes gives the same string, since all their transpositions preserve adjacency. This makes the code invariant under relabelling. An identical adjacency string also gives an explicit isomorphism. The numbers of distinct codes agree with the independent counts through ten absent pairs. All four resulting lists are tested by counting internal edges on every cut.

**Full witness replay.** For T at `1cdd297` run the following at its root with Python 3.10+, C++20 with assertions enabled and nauty's `geng` (or `nauty-geng`). The drivers accept `GENG` as the path to the executable.

~~~sh
python3 -B ci/graphs.py --workers 1
python3 -B ci/cuts.py --workers 1
python3 -B ci/prices.py
~~~

For H at `b7072ef`, `python3 -B ci/graphs.py --order 12 --workers 1` reproduces both order-twelve batches. To run just the one used here, set `GENG` to the executable and use the following in Bash from the H root. Compare the output with [the first order-twelve line](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/graphs.txt#L10).

~~~bash
set -euo pipefail
tmpdir=$(mktemp -d)
c++ -std=c++20 -O3 src/verify.cpp -o "$tmpdir/verify"
result=$("$GENG" -q -d2 12 12:20 | "$tmpdir/verify" 12 2 20)
test "$result" = '12 2 38467114 1216 0 0 38465898 0 0'
printf '%s\n' "$result"
~~~

The large witnesses are generated and checked in the stream. The linked text files record totals. Correct totals alone cannot rule out a missing class replaced by a duplicate. The original large runs rely on the graph generator for representative coverage. The companion checks class counts separately and proves coverage by distinct codes for the four small residual lists. It does not repeat the large witness searches. The [Lean reduction](https://github.com/Javilop/erdos-719-tight-families/blob/b537bfdf019aeb92b5bc4d6d980e68c00156b7ba/formal/HereditaryEnd.lean#L55-L65) takes SL as an explicit input.

This note follows Javi Lopez's arguments with assistance from OpenAI Codex.
