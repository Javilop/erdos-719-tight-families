# The strict case through 29, from link bounds to a contradiction

**Javi Lopez · 28 December 2026 · [#719, 4zz7qr](https://erdosproblemaday.com/submission/4zz7qr)**

This is a proof of the last implication in [the paper](paper.tex), §§27–41. It starts at the end of §26. It retains the graph input below. It replaces the price search of §§33–37, the recursive cut table of §38 and the dynamic program of §40 by a direct inequality for each pair of point states. The manuscript and the classification through 23 are unchanged.

Run **python3 -IBS strict_replay.py** with Python 3.10 or later. [The program](strict_replay.py) reads only [one integer file](dual-data.txt). It does no optimization. It verifies all designs, arithmetic and final margins in this note. The reductions are written proofs. There is also a [second calculation](dual_check.py) with the same prices but different degree relaxations and rounding. OpenAI Codex assisted with the proof and both implementations.

## 1. Starting assumptions

A row is a four-set. Two rows touch if they share a triple. A packing contains no touching pair of rows. A cover buys triples hitting all rows by inclusion. Write $\nu,\tau$ for the two optima, maximum and minimum respectively. In a family of triples the same definitions use pairs instead. At an active point $v$, deleting $v$ from each row through it gives its link $T_v$. Write $p_v=\nu(T_v)$ and $t_v=\tau(T_v)$.

Suppose a smallest counterexample $F$ has $m=\nu(F)\le29$ and $\tau(F)>3m$. The following are the inputs used here.

1. **Deletion.** From [the hereditary reduction, §4](HEREDITARY-EQUALITY.md), $25\le m\le29$. In a link, take any packing of size $b>0$. Covering the *other* triples touching it costs at least $2b+1$ pairs, or at least $2b+2$ if $b\ge m-23$. For every triple family of packing number $u\le10$, deleting the members of **some** maximum packing leaves a family coverable by $2u$ pairs (TD, [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)). In particular, applying the first bound to every maximum packing gives $p_v\ge11$. The extra unit now gives $t_v\ge2p_v+2$.
2. **Packing estimates.** Use [the three prices B](PACKING-PRICES.md) and [the witness and total estimates of §3](HEREDITARY-EQUALITY.md). Their exact numerical content for this proof is given in §2 below. The witness cover buys at most $4m-3\ell-J(k)$ labels. Strict failure therefore gives $3\ell+J(k)\le m-1$.
3. **Pair graphs.** Use the graph lemma in [Small Links, §§1–2](SMALL-LINKS.md). In a triple family of packing number $p\ge11$, suppose deleting any maximum packing leaves cost at least $2p+1$. At a point $u$ form the graph with edges $xy$ for triples $uxy$. If nonempty and without a reduction as defined in §3 below, its active order $q$ is at least five and its edge count is at least $w_p(q)$.

| $p$ / $q$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 10 | 14 | 16 | 18 | 19 | 20 | 23 | 21 |
| 12 | 8 | 12 | 14 | 16 | 18 | 19 | 22 | 21 |
| 13 | 8 | 11 | 12 | 15 | 17 | 19 | 21 | 17 |
| 14 | 8 | 11 | 12 | 13 | 14 | 16 | 20 | 17 |
| at least 15 | 8 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |

Set $w_p(0)=0$ and use $w_p(q)=q+1$ above 12, justified below. These are the same nine graph batches, including the two 21s at order 12. The two special structural exits at $p=11$ in Small Links already meet the floors 19 and 20 here. Only the graph lemma is applied to a residue. It has no assumption on the links at its other points. The upstream use of [the through-nine theorem](https://erdosproblemaday.com/submission/xhqdnr) and completeness of the graph listings remain. The point-link lemma is upstream of the deletion input. None of those inputs is established by the price calculation.

**One consequence of deletion.** In $T=T_v$ write $p=p_v$. Suppose deleting a packing of size $b$ and all its neighbors costs at most $2b+1$ pairs, *including* the packing. Then $b<m-23\le6$. For the residue $R$ put $u=\nu(R)$. Taking all pairs of a maximum packing gives
$$
3u\ge\tau(R)\ge2p+1-2b,\qquad 3(b+u)\ge2p+1+b\ge24 .
$$
For any maximum packing $Q$ of $R$, a cover of $R\setminus Q$ of cost at most $2u$ would contradict the extra unit applied to the combined packing of size $b+u$. Thus $R$ has the post-deletion property of input 3 and TD gives $u\ge11$. In particular use the three pairs of a single triple for $b=1$. Then $p\ge12$.

## 2. At most seventeen points (§27)

Let $n$ count the active points of $F$. Each link uses at least twelve points since splitting eleven into five and six buys all internal pairs for 25, whereas $t_v\ge26$. Thus $n\ge13$. Write $\delta=\sum_v(p_v-12)$.

For a maximum packing let $d_v$ count its rows through $v$, $P_v$ be their projections in $T_v$, and $A_v$ the triples of $T_v$ touching none of $P_v$ and outside $P_v$. A private replacement touches exactly one packed row and lies outside the packing. A book has at least three private replacements through one common triple. Count by $c_v$ books with tip $v$ for which no other packed row uses two points of that triple. The bounds B give
$$
 t_v\le B_v=3d_v-2c_v+\tau(A_v),\qquad
 \tau(T_v\setminus P_v)\le3d_v-3c_v+\tau(A_v).
$$
Choose a maximum packing with $\sum B_v\ge26n+2\delta+4$ as follows. If every $t_v\ge2p_v+4$ any packing works. Otherwise choose a link with $t_v\le2p_v+3$ and lift a maximum packing of that link. Buying its $p_v$ triples and lifting a link cover through $v$ covers the lifted rows and all their neighbors. The remainder packs exactly $m-p_v$ rows. A smaller packing number would give total cost at most $p_v+t_v+3(m-p_v-1)\le3m$ by minimality. Extend by this remainder. Now $d_v=p_v$, $A_v$ is empty and $2p_v+2\le3p_v-3c_v$. Thus $B_v\ge3p_v-2\lfloor(p_v-2)/3\rfloor\ge2p_v+6$ at this point, four above the basic bound.

Count books by $b$ and those with at least five private replacements by $\ell$. Of the other rows let $s,a$ count those with at least two or exactly one replacement. Among the latter group the shared triples by the new point of the replacement, and let $k$ sum the packing numbers in these groups. Then $k\le a$ and $k=0$ exactly when $a=0$. The estimates in input 2 give
$$
\begin{aligned}
 b+s+a&\le m,\qquad 3b+s+[a>0]\le m-1,\qquad 3\ell+J(k)\le m-1,\\
 \sum B_v&\le12m+4b+(n-10)\ell+2s+\min(3k,\lfloor(a+k)/2\rfloor).
\end{aligned}
$$
Here $J(0)=0$, $J(1)=1$ and $J(k)=1+\lceil k/2\rceil$ otherwise. Relax $m$ to 29 on the right, retaining the same counts. There are 96,360 possible tuples $(b,\ell,s,a,k)$ under these constraints. The function **supports** takes the maximum of the displayed upper bound.

| $n$ | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|
| upper bound | 423 | 430 | 438 | 446 | 454 | 462 |
| $\delta$ at most | 40 | 31 | 22 | 13 | 4 | impossible |

Further points increase the upper bound by at most nine each, since $\ell\le b\le9$. Put $\Delta=40-9(n-13)$ and $i_v=\min(16,p_v)-12$. Then $\sum i_v\le\Delta$.

## 3. What remains off an edge (§§28–32)

In a graph a reduction is a nonempty matching and at most that many vertices covering all **other** edges incident to its ends. The graph $\Gamma=\Gamma_{uv}$ with edges $xy$ for $uvxy\in F$ has no reduction. Otherwise lift each matched edge $xy$ to $uxy$ in $T_v$. A neighboring triple without $u$ contains one of the matched pairs. One through $u$ contains $u$ and a cover vertex. This contradicts the first deletion inequality.

**Tree bound.** Work on the $q$ active vertices of a graph without a reduction. Any nonempty independent set $I$ has $|N(I)|>|I|$. If not, maximize the nonnegative difference $|I|-|N(I)|$ over nonempty independent sets. Hall matches $N(I)$ into $I$. Indeed a deficient subset of $N(I)$ would have fewer neighbors in $I$ than its size, and removing these neighbors from $I$ increases the difference while leaving a nonempty set. Buying $N(I)$ now gives a reduction.

After deleting any nonempty set $Z$ of size $s$, fewer than $s$ components can be trees, counting isolates. To see this, in each tree with a perfect matching take that matching. It is unique, so after removing its edges the remaining edges have vertex cover cost at most the matching size minus one by König's theorem. For each other tree start at an exposed vertex of a maximum matching and follow alternating paths starting with an unmatched edge. The even reachable vertices form an independent set with one fewer neighbor inside the tree. Each odd reachable vertex must be matched, and its matched successor accounts for one even vertex besides the root. Any even vertex can be exposed by flipping its path. This includes the one-vertex tree.

For any $k>0$ trees of this latter type, strict expansion gives at least $k+1$ neighbors of the combined even sets in $Z$. Use Hall to match one exposable vertex per such tree into distinct points of $Z$. In each tree use an internal maximum matching leaving that vertex free. Buy a cover of the whole tree at its internal matching cost by König. Buy all of $Z$ as well. If there are $s$ or more trees, the savings in the perfectly matched trees and the additional matching edges into $Z$ pay for $Z$. This is a reduction. Thus the remaining graph has at least $q-2s+1$ edges, counting a loss of one relative to its order for each tree.

In particular the minimum degree is at least two. A cycle component admits a reduction by taking a maximum alternating matching and covering the other edges one per vertex, using the unmatched vertex for both its edges on an odd cycle. Hence the edge count $g$ is at least $q+1$.

**Remove an edge and its ends.** Fix $xy\in\Gamma$. In $\Gamma-\{x,y\}$ take a reduction of greatest matching size $j$, allowing the empty one. Write $J$ for the matching and $C$ for its cover. After removing the ends of $J$ no further reduction is possible, since it could be appended. After discarding $I$ isolates let the active order be $r=q-2-2j-I$.

In $T_v$ delete $uxy$ and all $uab$ for $ab\in J$, together with their neighbors. The three pairs of $uxy$, the $j$ pairs $ab$, and the pairs $uc$ for $c\in C$ suffice. Apply §1 with $b=1+j$. Thus $j\le4$, the packing number of the residue lies in $[11,p_v-1-j]$, and $j\le p_v-12$. Its graph at $u$ is precisely the remaining graph of order $r$ if nonempty. This explains why the graph input applies twice.

In fact $|C|=j$ since a smaller cover together with $x,y$ would work for the enlarged matching in $\Gamma$. For the same reason at least $j$ edges other than $J$ meet its ends after $x,y$ are removed. Consequently the graph off $x,y$ has at least $2j+w_{p_v-1-j}(r)$ edges, using monotonicity of the table.

**Isolate count.** Delete $\{x,y\}\cup C$ instead. Each matched edge untouched by $C$ is an isolated edge and one with just one end bought leaves a singleton. This supplies at least $|C\setminus V(J)|$ tree components. The discarded isolates outside $C$ supply at least $I-|C\setminus V(J)|$ further ones. The tree bound gives $I\le j+1$.

* For $j=1$ write $J=\{ab\}$. If one end is a leaf after deleting $x,y$, that leaf together with the $I$ isolates is independent with at most three neighbors in $\Gamma$, so $I\le1$. Otherwise both ends have just the same one further neighbor, since a single vertex covers their other edges. At most one isolate already existed off $x,y$ by strict expansion. A new isolate requires a triangle component off $x,y$. If both occur, the old isolate $w$ sees $x,y$, and some triangle vertex $a$ sees, say, $x$, since the original graph has no triangle component. With $b,c$ the other two vertices, match $ax,wy,bc$ and buy $x,y,a$. This is impossible.
* For $p_v=12$, every deletion has $j=0$. A vertex of degree two with neighbors $b,c$ would become a leaf by deleting an edge from one of $b,c$ to the outside of these three points. Such an edge exists by the degree bound and exclusion of triangle components. A leaf gives a reduction, so the minimum degree here is at least three, and $I=0$.

For $p=\min(p_v,16)$ define $c_0$ as the minimum of $2j+w_{p-1-j}(r)$ subject to the constraints just proved, including $r=0$ or $r\ge5$. An empty set excludes the order. The resulting minimum and the floor on $g$ stabilize at $p=16$. The program checks this directly for all $5\le q\le15$ and $16\le p_v\le29$. For $p=13,q=8$ we may raise $g$ from 15 to 19. Indeed $j=1$ would give $r=3$ or 4. Thus $j=0$, leaving at least 12 edges unless a point becomes isolated, in which case at least eight remain. At most eight edge choices isolate a point, as each such degree-two point determines the edge. Averaging $g+1-d_x-d_y$ over edges and using $\sum d_x^2\ge4g^2/q$ gives $g/2+1\ge12-32/g$, which fails for $15\le g\le18$.

**Bounds on degrees.** For an edge the endpoint sum is at most
$$
 H=\min(2q-2,g+1-c_0,g-q+4).
$$
The last term follows from the tree bound with $s=2$, giving $g-q+3$ for a nonedge. With $s=1$ it caps each degree by $g-q+1$. Necessarily $4g\le qH$ by the same averaging argument. All these restrictions apply on choosing the end of the pair $uv$ with smaller $i_v$.

## 4. A price on a row (§§32–36)

Embed the active points in $N=14,14,16,16,20$ points respectively for $n=13,\ldots,17$ and put $D=N-3$. Use a family of four-sets in which every triple has exactly one completion. These are the three small constructions in **designs**.

* On 14 take the 13 rows in **BASE** and all their simultaneous translates modulo seven in the two layers $0,\ldots,6$ and $7,\ldots,13$. The list was found by exact cover on triple orbits.
* On 16 take the zero-sum rows of the four-dimensional binary vector space.
* On the nine points of the affine plane over three elements add a tenth point to every line and take also all four-point circles of nonzero squared radius. Three noncollinear points have a unique center by the two linear equations for equal squared distances. Lines cannot lie on circles, since the quadratic form is anisotropic. Double each of the ten points, take every even-parity lift of each row and add both copies of every pair of base points.

The check **incidence** explicitly compares the lists of triples with all triples without repetition. The designs have 91, 140 and 285 rows.

In each round take a fresh uniform permutation of this design. Select all rows of $F$ still present that occur in the design. Remove them and all their neighbors. The entire selection is a packing. A particular row $U$ is in the design with probability $1/D$. Given exclusion, each of its four faces has an outside completion. These are distinct, since two identical completions would give two design rows meeting in a triple. By symmetry the four completions are a uniform injection outside $U$.

Write $d_1\ge d_2\ge d_3\ge d_4$ for the original face degrees of $U$. They lie in $[2,n-3]$ by the pair-graph minimum degree. Reveal the completions in this order. The chance a round avoids $U$ and every original neighbor is at least
$$
 P=\frac{D-1}{D}\prod_{i=1}^{4}\frac{\max(0,D-i+1-d_i)}{D-i}.
$$
Indeed at step $i$ there are $D-i$ choices, at most $d_i-1$ forbidden. Requiring such avoidance in the first $j$ rounds and inclusion in the next gives selection probability at least $P^j/D$ there. Sum over rounds, then rows, to obtain $\sum_U(1-P)^{-1}\le Dm$.

For each order read symmetric prices $\lambda(a,b)$ in increasing upper-triangular order from records **w**, in integer units. For every sorted quadruple, multiplying by the common denominator checks
$$
 (1-P)\sum_{j<k}\lambda(d_j,d_k)\le6\cdot10^5 .
$$
Each of the six active pairs $uv$ in $U$ contributes the price of the two faces through that pair, whose degrees are the endpoint degrees of its corresponding edge in $\Gamma_{uv}$. Writing $W_{uv}$ for the sum of edge prices in this graph, every row contributes six times in the undirected sum. Therefore
$$
 2\sum_{\{u,v\}} W_{uv}\le 12\cdot10^5 Dm. \tag{1}
$$

## 5. Lower bounds without searching degree lists (§§34–37)

Here are the exact rules for recomputing a lower bound for each $W_{uv}$. For each $q,p$ use §3 and try $w_p(q)\le g\le\binom q2$, including the raised floor for $(p,q)=(13,8)$. Require $4g\le qH$. Write $l=3$ if $p=12$ and $l=2$ otherwise. Every degree is at most $M=\min(q-1,H-l,g-q+1)$.

Try each **attained** maximum degree $d$ between $\lceil2g/q\rceil$ and $M$. A point attaining it has $d$ neighbors of degree at most $A=\min(d,H-d)$ and $q-1-d$ other vertices of degree at most $B=\min(d,g-q+3-d)$. Require $d+dA+(q-1-d)B\ge2g$. A nonempty group must have its cap at least $l$. Allow degrees in the union of $\{d\}$ and the intervals from $l$ through the caps of the nonempty groups. Allow any unordered pair $a\le b$ in this union with $a+b\le H$, including repetitions.

Use two records **r** per case, keyed by $(q,g,l,M,H,0)$ and $(q,g,l,d,H,1)$. Their fields are a signed integer $y$, nonnegative $z$ (zero in the first record) and pairs $(k,w_k)$ with $w_k\ge0$. Omitted records or coefficients mean zero. In either record put
$$
 f(a)=\frac{y+z[a\le H-d]+2\sum_{k\le a}w_k}{a},\qquad
 u=\min_{a,b}\left(\lambda(a,b)+\sum_{k\le b}w_k-f(a)-f(b)\right).
$$
Then
$$
 W_{uv}\ \ge\ \lfloor gu\rfloor+qy+dz-(g-q-1)\sum_k w_k. \tag{2}
$$
In the endpoint sum each vertex contributes once after division by its degree. At least the $d$ neighbors of a maximum point contribute the $z$ term. For fixed $k$ put $S=\{x:d_x\ge k\}$. The charge $2|S|$ loses one unit for every edge meeting $S$. At most $g-q-1+2|S|$ such edges exist by the tree bound, and for empty $S$ use $g\ge q+1$. This proves (2). The program clears denominators by a least common multiple and rounds **after** multiplying by $g$. Take the better of the two records, then the least bound over $d,g$. A ceiling of $10^{10}$ weakens large bounds and can stand for an impossible graph. Orders excluded already by the residual test are skipped.

## 6. The link shadow (§§37–39)

The shadow at $v$ is the graph of all pairs in triples of $T_v$. Write $h$ for its order, $e$ for its size and $i=i_v$. It has $12\le h<n$. Its degree at $u$ equals the order $q$ of $\Gamma_{uv}$, hence is at least five. Each cut leaves at least $t=26+2i$ internal edges since these cover $T_v$.

We need a lower bound $E$ on $e$ and an upper bound $L$ on the number of degree-five points. Let $K(h)=\lfloor(h-1)^2/4\rfloor$ be the internal pairs of a balanced cut. Require $t\le K(h)$. Averaging over balanced cuts gives $E=\lceil t\binom h2/K(h)\rceil$ initially. Take the maximum also with the applicable bounds below.

**Few absent pairs.** At $h=12$, or $h=13,t\ge32$, use $\binom h2-K(h)+t$. Indeed $K(h)-t+1\le5$ absent pairs, if available, could all be placed within the two sides. In their graph a component of size at least four has at most six vertices and leaves at most two other edges. Otherwise group nontrivial components until at least four vertices are reached or all are used. The group has at most six points and at most six further nonisolated points remain. Place isolates freely. This gives fewer than $t$ internal shadow edges.

**Nine absent pairs.** For $h=13,t=30$, use 70. Suppose nine pairs are absent and keep just nine as a graph on the 13 points. Its maximum degree is at most seven. It admits a $6+7$ split with at most two edges crossing, leaving at most $36-7=29$ internal shadow edges. Here is the split.

* There are at least four components and the largest has size $b\le10$. If $b\le7$, whole components suffice except at sizes $4,4,4,1$. Indeed a five can join a one or a two, and a four can join a two, a three or two ones. With sizes at most three take larger first to reach six or seven. In the exception each four is a tree. Take one four, the singleton and a leaf of a second tree.
* If $b=8$ take a vertex of degree at most two in that component and the five outside points. For a tree of size nine or ten, take the neighbor of an endpoint of a longest path and all its leaf neighbors. This branch has size two through seven, since only its next neighbor along the path is outside it. If needed for size ten, add another leaf to reach three. For a unicyclic component of size nine take two leaves, or a single leaf and its neighbor of degree at most three, or two consecutive cycle vertices if there are no leaves. These exhaust the possibilities. Both pieces have size at most seven, so assign the larger to the side of seven and the smaller to the side of six. At most one edge remains outside the component, and the spare capacities sum to at least three, so its ends can stay together.

**A large matching.** For $h=13,14$ and $t\ge28$ use $2t+\lfloor h/2\rfloor$. There is a matching of size $\lfloor h/2\rfloor$. Otherwise Tutte's theorem gives $s$ vertices whose removal leaves at least $s+2$ odd components, or $s+3$ for odd $h$ by adjoining a universal vertex first and using parity. A violating deletion in the augmented graph includes that vertex. For $s=0$, a disconnected graph of minimum degree five here has two components of orders six through eight. Balanced splits in each leave at most 18 internal edges. For $1\le s\le4$ each component has at least $6-s$ points and $s+(s+2)(6-s)>14$. Otherwise $5\le s\le6$. Use the removed set as one side of the cut. The internal count is at most $\binom s2+\binom{h-2s-1}2\le15$ by putting all spare vertices of the rest in one component. This proves the matching claim. Independently orient the matched pairs across a cut by fair coins, assigning the unmatched point independently if present. The expected internal count is half the number of edges outside the matching.

**Degree five.** If there are $k>0$ such points set them aside. Split the rest evenly with as many neighbors of the first point as possible on a larger side. Insert it opposite those neighbors and each further point on its cheaper side. Thus
$$
 t\le K(h-k)+\max(0,5-\lceil(h-k)/2\rceil)+2(k-1).
$$
Use $L=k-1$ at the first failure for $k<h$, or $h$ otherwise.

## 7. Sum over both ends (§§40–41)

Read a nonnegative slope $B$ from the **n** record. Every possible state $(h,i)$ of §6 has a **v** record with coefficients $a,b,c,d$, the last three nonnegative. At $v$ charge a neighbor of index $j$ and pair order $q$ the amount
$$
 a+bq-cj-d[q=5]-\eta .
$$
For each ordered pair of states and $5\le q<\min(h_v,h_u)$ compare the sum of the two charges at $\eta=0$ to twice the bound (2) minimized as in §5, using $p=12+\min(i_v,i_u)$. The program takes $\eta$ to be the smallest common nonnegative integer covering every deficit, i.e. half the largest positive deficit rounded up.

Since $\sum_u q_{uv}=2e$ at $v$ and neighboring indices sum to at most $\Delta-i$, set
$$
 A=\min_{(h,i)}\{ha+2Eb-c(\Delta-i)-Ld+Bi\}.
$$
The total charge at $v$ is at least $A-Bi-(n-1)\eta$. Thus (1) would require the following margin to be nonpositive:
$$
 n(A-(n-1)\eta)-B\Delta-12\cdot10^5 D\cdot29 .
$$

| $n$ | face quadruples | ordered comparisons | $\eta$ | margin |
|---|---:|---:|---:|---:|
| 13 | 495 | 50 | 28 | 494,912 |
| 14 | 715 | 397 | 31 | 494,142 |
| 15 | 1,001 | 1,119 | 47 | 399,184 |
| 16 | 1,365 | 2,266 | 38 | 990,608 |
| 17 | 1,820 | 3,888 | 44 | 986,990 |

All margins are positive. This excludes every strict counterexample under the inputs in §1. The first three margins differ from [the earlier computation](DUAL-4zz7qr.md) because §5 splits neighbors and nonneighbors of an attained maximum and uses a common denominator before rounding. Both calculations use the same graph floors and integer prices. As controls the new check rejects duplicating or losing a design row, setting all prices too high, and setting them all to one.

## 8. Lifting the bound (§41)

For rank $k>4$ choose an active point and take a maximum packing of its link, say with $p$ members. Induction on rank buys at most $(k-2)p$ link faces, which lift through the point. Buy also the $p$ packed link members as faces. Remaining rows avoid the point and the packing faces, so their packing number is at most $\nu-p$. Induction on the number of rows gives total cost at most $(k-1)\nu$ for $\nu\le29$.

For simplices of a simple $r$-uniform hypergraph ($r\ge3$), group their supports by the first $r-3$ points in a fixed order. Delete these prefixes and split each family of four-sets into components under sharing a triple. It suffices that each component have packing number at most 29. At rank four sum the bounds, since packings combine across components. At higher rank choose the first active point in the lifting proof. Its link inherits the shorter prefix condition. Removing rows from the remainder can only split components or delete rows. Hence we can cover all simplex supports with at most $r\nu$ edges. Deleting the cover leaves a simplex-free hypergraph, so packing $\nu$ simplices and using single edges elsewhere costs $|E|-r\nu\le \mathrm{ex}_r(n,K^{(r)}_{r+1})$ parts.

This is the restricted result for the specified components. It leaves the general Erdős–Sauer problem open.
