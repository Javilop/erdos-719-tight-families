# An alternative last comparison for #719, 4zz7qr

The [submission](https://erdosproblemaday.com/submission/4zz7qr) gives a covering inequality through packing number 29 and an equality theorem through 23. This supplement concerns the **strict counterexample** at the end of the first argument. It gives a second proof from the inputs below, using different weights. None of the price entries printed in §§35–36 serve as input. The calculation does not enumerate sorted degree lists or run the last dynamic program. It also removes the imported twelve-point cut bounds G3 from this route.

**Scope.** We retain §§21–32 of [the paper](paper.tex), including the external graph bounds G2 in §31, the repeated designs (including the construction in §36), the row probability calculation of §33, the shadow interpretation of §37, and the nine-missing-pairs lemma of §39. See [the reduction note](REDUCTIONS-4zz7qr.md) for the other dependencies of these statements. The argument here is conditional on those inputs. In particular it does not verify the full point-link, deletion or small-link inputs. The earlier equality argument and the higher-rank lifting do not change.

Run **python3 -IBS dual_check.py** with Python 3.10 or later. [dual_check.py](dual_check.py) checks the [integer certificate](dual-data.txt) with the standard library, independently of the original programs. A numerical linear program helped find the coefficients. Only their exact inequalities are used. OpenAI Codex assisted with the argument, certificate and checks.

## 1. Quantities at each point

In a strict counterexample write $n$ for the active order and $m$ for the packing number. We have $13\le n\le17$ and $m\le29$. Write $i_v=\min(16,p_v)-12$, with $p_v$ the packing number in the point link. By §27,
$$
0\le i_v\le4,\qquad \sum_v i_v\le\Delta=40-9(n-13).
$$
For each active pair $uv$ let $q$ be the order of its graph $\Gamma_{uv}$. The shadow of the link of $v$ is a graph on $h=h_v$ neighbors, with $12\le h<n$. Its degree at $u$ is $q$, so $5\le q<h$. Every cut leaves at least $t=26+2i_v$ edges internal to the sides. We need a lower bound $E$ on its number of edges and an upper bound $L$ on the number of degree-five vertices.

Write $K(h)=\lfloor(h-1)^2/4\rfloor$. A balanced split leaves exactly $K(h)$ internal pairs. Exclude $t>K(h)$ and use $E\ge\lceil t\binom h2/K(h)\rceil$ by averaging. Take the maximum with these additional lower bounds.

* For $h=12$, or $h=13$ and $t\ge32$, use $\binom h2-K(h)+t$. Otherwise select $K(h)-t+1\le5$ missing pairs. They fit inside a balanced split. Indeed a nontrivial component of size at least four has at most six vertices and leaves at most two other edges. If all components have size at most three, group nontrivial ones until at least four vertices are reached, or until exhausted. The group has at most six vertices and at most six other nonisolated vertices remain. Complete the split with isolated vertices of the selected graph. This contradicts the required internal count.
* For $(h,t)=(13,30)$ use 70 by §39.
* For $h=13,14$ and $t\ge28$ use $2t+\lfloor h/2\rfloor$, by the matching argument below.

For the last bound there is a matching of size $\lfloor h/2\rfloor$. Otherwise [Tutte's theorem](https://www.isibang.ac.in/~d.yogesh/Course_Notes/DM1/Ch6.S5.html) gives $s$ vertices whose removal leaves at least $s+2$ odd components for $h=14$, or at least $s+3$ for $h=13$. In the odd case add a universal point before applying the theorem. A violating deletion must include that point, and $s$ counts only old vertices. The extra unit in each case comes from parity. For $s=0$ a disconnected graph of minimum degree five on 13 or 14 vertices consists of two components of orders six to eight. Splitting each evenly leaves at most 18 internal edges. For $1\le s\le4$ each surviving component has size at least $6-s$, and $s+(s+2)(6-s)>14$. For $s\ge5$ we have $s\le6$. Use the deleted vertices as one side of a cut. The rest has at least $s+2$ components, so at most $\binom{h-2s-1}2$ edges by concentrating all spare vertices in one component. The total internal count is at most 15. This proves the matching claim. Place each matched pair on opposite sides by independent fair coins and place any unmatched point independently. The expected internal count is half the number of edges off the matching.

For $L$, suppose $k$ degree-five vertices are set aside. Split the remaining $h-k$ points evenly with as many neighbors of the first set-aside vertex as possible on a larger side. Insert it opposite those neighbors, then insert each other set-aside vertex on its cheaper side. Thus
$$
t\le K(h-k)+\max(0,5-\lceil(h-k)/2\rceil)+2(k-1).
$$
A failure gives $L\le k-1$. Otherwise the trivial bound $h$ suffices. For example $h=14,t=28$ permits at most three degree-five vertices.

## 2. Pricing a pair graph without degree-list enumeration

Use integer units of $10^{-5}$. For each $n$, the rows marked **w** give symmetric prices $\lambda(a,b)$ in upper triangular order $2\le a\le b\le n-3$. The checked inequality for every sorted quadruple of face degrees is
$$
(1-P_D)\sum_{j<k}\lambda(d_j,d_k)\le6\cdot10^5,
$$
where $P_D$ is the avoidance bound from §33 and $D=11,11,13,13,17$ in order. With $W_{uv}$ the sum of prices over the edges of $\Gamma_{uv}$, the repeated designs give
$$
2\sum_{\{u,v\}} W_{uv}\le 12\cdot10^5 Dm .
$$
Each row supplies six edge prices. Only active pairs enter this sum.

Take the endpoint with smaller $i_v$ and put $p=12+i_v$. Use the graph bounds of §§29–32 on its side. The checker recomputes the allowed residual orders, the lower bound on $g$ (number of edges), and the residual edge floor $c_0$. It checks that $p\ge16$ gives the same inputs as 16. The minimum degree is at least $\ell=2$ and at least three for $p=12$. By §28, removing a nonempty set of $s$ vertices leaves at least $q-2s+1$ edges. Hence the maximum degree is at most $g-q+1$. The sum of the degrees of two vertices is at most $g-q+3$ for a nonedge and, for an edge, at most
$$
H=\min(2q-2,g+1-c_0,g-q+4).
$$
Discard $4g>Hq$ by summing degrees over edge endpoints and applying Cauchy. A degree cap is $M=\min(q-1,H-\ell,g-q+1)$.

We can use this cap directly or split according to the actual maximum degree $r$ from $\lceil2g/q\rceil$ through $M$. In a split case all other degrees are at most
$$
R=\min(r,\max(H,g-q+3)-r).
$$
When $r=q-1$ replace the maximum in this formula by $H$. Thus $r+(q-1)R\ge2g$. The $r$ neighbors of a maximum point have degree at most $H-r$, giving $r(H-r)+(q-r)r\ge2g$. For each edge with sorted endpoint degrees $a,b$ demand $a\le R$ and either $b\le R$ or $b=r$. In the unsplit case use $r=R=M$ without the two tests that require attainment.

Each **r** row supplies $(q,g,\ell,r,H,\epsilon)$ with $\epsilon=1$ in a split case and zero otherwise, then a signed $y$, nonnegative $z$, and pairs $(k,w_k)$ with $w_k\ge0$. Absent coefficients vanish. Require $z=0$ unless $\epsilon=1$. Subtract the following from the edge price and round the remainder down to an integer:
$$
 y(1/a+1/b)+z\sum_{d\in(a,b)}[d\le H-r]/d
 +\sum_k w_k\left(2\sum_{d\in(a,b)}[d\ge k]/d-[b\ge k]\right).
$$
Count both endpoints even if equal. Let $u$ be the minimum remainder over eligible endpoint pairs. Then
$$
W_{uv}\ge gu+qy+rz-(g-q-1)\sum_k w_k .
$$
Indeed, a vertex contributes one in the reciprocal-degree sum. The second term of the edge charge counts at least $r$ vertices when its coefficient is positive. For the last term let $S$ contain the vertices of degree at least $k$. At most $g-q-1+2|S|$ edges meet $S$ by §28. For $S$ empty use $g\ge q+1$. This proves the bound. Take the better of the unsplit bound and the minimum over split cases, then minimize over all admissible edge counts. The finite sentinel in the program only caps lower bounds or represents an impossible case.

## 3. Summing at the two ends

Each **n** row gives the order and slope $B\ge0$. Each **v** row gives $h,i,a,b,c,d$ with $b,c,d\ge0$. For a neighbor of index $j$ charge
$$
a+bq-cj-d[q=5]-\eta.
$$
Compare the two charges together with twice the lower bound on $W_{uv}$ for every pair of states and every possible $q$. The checker takes the smallest common nonnegative integer $\eta$ that makes all comparisons hold. At a vertex of state $(h,i)$ its charges sum to at least
$$
ha+2Eb-c(\Delta-i)-Ld-h\eta .
$$
Here the sum of the neighboring indices is bounded by $\Delta-i$ even if some vertices are not neighbors. Let $A$ be the minimum of $ha+2Eb-c(\Delta-i)-Ld+Bi$ over all states. The contradiction is the strict positivity of
$$
n(A-(n-1)\eta)-B\Delta-12\cdot10^5 D\cdot29.
$$

| Order | Face quadruples | State and order comparisons | Correction | Final margin in integer units |
|---|---:|---:|---:|---:|
| 13 | 495 | 34 | 33 | 494132 |
| 14 | 715 | 226 | 49 | 490866 |
| 15 | 1001 | 608 | 70 | 394354 |
| 16 | 1365 | 1205 | 38 | 990608 |
| 17 | 1820 | 2042 | 44 | 986990 |

The checks reject both uniformly inflated and uniformly depleted prices at every order. This calculation certifies the final comparison in ordinary integer arithmetic, with the combinatorial reductions still written proofs.
