# Hereditary equality through 23 and the extra unit

This is a separate argument for [Reduction 1](REDUCTIONS-4zz7qr.md) in the four-set case. It replaces the appeals to the global covering inequality through 23 at [§22](paper.tex#L781-L790) and [§26](paper.tex#L929-L952). We first classify equality **under a hereditary hypothesis**. Minimality then supplies that hypothesis for the remainders in the strict case.

[Lean check of the conditional argument](formal/README.md). The point-link lemma, triple deletion theorem, packing price bounds and small-link implication are explicit inputs. The design inequalities and their averaging proof are checked in Lean. The formal proof does not invoke the full inequality through 23.

## Statement

Let $G$ be any finite family of distinct four-sets, called rows. A label is a triple. Rows touch if they share a label, including when equal. Write $\nu$ for maximum packing size under mutual avoidance and $\tau$ for the least number of labels covering every row by inclusion. Use the same notation on triples, there taking pairs as labels. A block comprises all five rows on a five-set. A block system is a union of blocks whose supports meet pairwise in at most two points, including the empty union.

Write $L_v(G)$ for the triples obtained by removing $v$ from rows through $v$. For a packing $Q$ of triples in $T$, put
$$
 N_T(Q)=\{A\in T\setminus Q:\text{ some }B\in Q\text{ shares a pair with }A\}.
$$
Thus a cover of $N_T(Q)$ need only cover the outside neighbours. Call $G$ hereditarily tight if $\tau(G)=3\nu(G)$ and **every** $H\subseteq G$ satisfies $\tau(H)\le3\nu(H)$.

Subject to the local inputs below, the following hold.

**Claim 1.** Every hereditarily tight $G$ with $\nu(G)\le23$ is a block system.

**Claim 2.** Suppose $F$ violates the inequality and every proper subfamily satisfies it. Put $m=\nu(F)$. In any link $T=L_v(F)$ and for every nonempty packing $Q\subseteq T$ of size $j$,
$$
 \tau(N_T(Q))\ge 2j+1,\qquad
 m-j\le23\ \Longrightarrow\ \tau(N_T(Q))\ge2j+2.
$$

**Claim 3.** Consequently $\tau\le3\nu$ through packing number **24**, and equality through 23 occurs precisely for block systems. Any inclusion-minimal violation in the range of the paper must have $25\le m\le29$.

Section 4 below deduces claims 2 and 3 from claim 1 and the point-link lemma alone. The argument for packing numbers 25 through 29 is separate.

## 1. Inputs and their scope

* **Point-link lemma P** ([§2](paper.tex#L79-L91), proof in [§§3–20](paper.tex#L106-L743)). Suppose $U_i=\{v\}\cup q_i$ form a nonempty packing in $G$. Remove these rows and all rows touching them. Suppose the remainder is a system of $b$ blocks and $\nu(G)$ equals the number of lifted rows plus $b$. If for every $i$ there is $x\notin U_i$ with $q_i\cup\{x\}\in G$, then $G$ is a block system or $\tau(G)<3\nu(G)$.
* **Triple deletion TD** ([Through ten, Theorem 1](https://github.com/Javilop/erdos-719-twenty-one/blob/7f4d3796490836b8f25d132d1f7ee476b7de6757/paper.tex#L59-L66)). If $p=\nu(T)\le10$ for a triple family, some maximum packing $Q$ has $\tau(T\setminus Q)\le2p$. Only the members of $Q$ are removed here.
* **Packing estimates B.** We state the three estimates for an arbitrary maximum packing in §3 below. They are the local estimates [of Eight, §§5–6](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/eight.tex#L256-L315), using the [simultaneous choice lemma](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/paper.tex#L483-L582).
* **Small-link bounds SL** ([§25](paper.tex#L903-L923), [Twenty-three, §§8–13](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/paper.tex#L301-L503)). Use the following implication on $n=12,13,14$ active points. At every active point let $p_v=\nu(L_v)\ge11$ and assume $\tau(L_v\setminus Q)\ge2p_v+1$ for every maximum packing $Q$ of its link. At every active pair assume the no-reduction test in §2 below. When $n=14$ assume also $\sum_v(p_v-11)\le13$. Then a link using eleven or twelve points contains at least 78 triples, and one using thirteen contains at least 73.

SL is an explicit local input. Its proof uses the [ordinary covering bound for triples through nine](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/nine.tex#L69-L71), graph and cut tables, including the [order-twelve rows of Fourteen](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.tex#L187-L235), and the same graph viewed at opposite ends of a pair. The [published graph-transfer check](VERIFICATION-GUIDE-4zz7qr.md#L83-L96) identifies the batches and the two uses of the same pair graph. The corresponding records are [the graph prices](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/graphs.txt), [the cuts](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/cuts.txt) and [the inherited order-twelve batches](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/graphs.txt). Completeness of these finite tests and their translation to the bounds are part of SL.

The separate [one-block argument in §5](paper.tex#L182-L215), discussed in [the point-link check](VERIFICATION-GUIDE-4zz7qr.md#L20-L29), belongs to P. None of P, TD, B or the stated implication SL assumes the global four-set inequality through 23.

## 2. Equality forces strict link conditions

Choose a nonblock hereditarily tight family $G$ with $m=\nu(G)\le23$ and as few rows as possible. It is nonempty. Every block costs exactly three labels since a label covers two of its rows and pairing the rows suffices. Distinct blocks of a block system share no label, so both $\nu$ and $\tau$ add.

**A deletion rule.** Delete a packing of $j>0$ rows together with every row touching it. Any packing of the remainder $H$ extends by all $j$ rows. If the deletion costs at most $3j$, then
$$
 3(m-j)\le\tau(H)\le3\nu(H)\le3(m-j).
$$
The middle inequality is hereditary. All subfamilies of $H$ also satisfy the inequality, so $H$ is hereditarily tight, has packing number $m-j\le23$ and has fewer rows. Hence $H$ consists of exactly $m-j$ blocks.

**Label multiplicity by changing the centre.** Suppose some label occurs only on a row $U$. Its other three labels cover the deletion at $U$, so the untouched family consists of $m-1$ blocks. There is a distinct row $V$ touching $U$. Otherwise the deletion costs only one, contradicting $3m$ since the untouched family costs $3(m-1)$.

Write $q=U\cap V$, $U=q+z$ and $V=q+x$. Use the singleton packing $U$ centred at $z$. This centre is chosen **after** paying for the deletion. The family of all rows touching $U$ is independent of the choice of centre, and $V$ supplies an alternative for $q$. Thus P gives a block system or a strict saving, both impossible. Every active label occurs at least twice. This argument uses no classification of pairwise touching families.

**Lift a link packing.** Let $T=L_v(G)$ and $Q\subseteq T$ be a nonempty packing of size $j$. Pay the $j$ triples in $Q$ and lift each pair covering $N_T(Q)$ by adjoining $v$. A row through $v$ touching the lifts is covered by these payments. A touching row avoiding $v$ necessarily contains a member of $Q$. Thus if $\tau(N_T(Q))\le2j$, the deletion rule applies. Multiplicity of the label $q$ of each lift $v+q$ supplies the alternative $q+x$ with $x\notin v+q$. All hypotheses of P hold, contradicting the choice of $G$. We have shown
$$
 \tau(N_T(Q))\ge2j+1.
$$
In particular for **every** maximum packing, $N_T(Q)=T\setminus Q$. Input TD gives $p_v\ge11$ and $t_v=\tau(L_v)\ge2p_v+1\ge23$. Ten points support a cover of any triples by twenty pairs, using the internal pairs of a balanced cut. Hence each link uses at least eleven points, and the number $n$ of active points of $G$ is at least twelve.

**No-reduction test.** At an active pair $uv$ let the edges of $\Gamma$ be the pairs $xy$ with $uvxy\in G$. If a nonempty matching $J$ admits at most $|J|$ vertices meeting every other edge incident to its ends, take $Q=\{uxy:xy\in J\}$ in $L_v$. Buy each matching pair and pair $u$ with each cover vertex. These at most $2|J|$ pairs cover $N_{L_v}(Q)$, distinguishing triples avoiding $u$ from those through it. This is impossible.

## 3. Excluding the minimal equality example

Here we give the support calculation so its use of heredity can be checked separately. Fix **any** maximum packing $M$. A private replacement lies outside $M$ and touches just one row of $M$. Those at the same row touch pairwise since two avoiding replacements would enlarge $M$. A book $H+d$ has at least three private replacements through $H$. All its replacements contain $H$ by pairwise touching. A clean book has no other packing row containing two points of $H$. Write $b$ for the number of books, $\ell$ for those with at least five replacements, and $s,a,z$ for the remaining nonbook rows with at least two, exactly one, and zero replacements. Thus $b+s+a+z=m$.

At $v$, let $P_v$ be the projections of the $d_v$ packing rows through $v$, obtained by removing $v$, $c_v$ the number of clean books $H+v$, and $A_v$ the link triples sharing no pair with $P_v$. The three estimates B, stated for this packing with no cutoff on $m$, are
$$
 \tau(G)\le4m-3b-s-\mathbf1_{a>0},\quad
 t_v\le B_v:=3d_v-2c_v+\tau(A_v),\quad
 \tau(L_v\setminus P_v)\le3d_v-3c_v+\tau(A_v).
$$
In particular $3b+s+\mathbf1_{a>0}\le m$ by equality.

For the role of the two clean-book corrections, one can see the deletion price directly. Buy a cover of $A_v$ and all pairs of projected rows except the $c_v$ clean bases. An escaping triple outside $P_v$ lifts to a row $R$ meeting a clean book through $v$. No packing row avoiding $v$ can touch $R$, as it would contain two points of that clean base. Thus all packing rows touching $R$ are omitted books through $v$, at most three. Write the escaping triple as $T$. Their bases are $T-x_i+y_i$ with the $x_i$ distinct and the $y_i$ distinct. At each book choose two possible private replacements whose added points are outside $R$. Of the at least three options only $x_i$ could be lost. Two choices at different indices can clash only by adding each other's $y$ points, since their interiors in $T$ meet in just one point. Thus each pair of indices rules out at most a quarter of the choices. At most three pairs leave a simultaneous choice, enlarging the packing together with $R$. This proves the deletion price. One more pair for each omitted base gives the ordinary price. The first estimate B is the separate simultaneous-choice cover cited above.

**A common parameter for two savings.** Write each single replacement as $F_i+v_i$ at row $U_i=F_i+a_i$. Let $S_v$ consist of the bases $F_i$ with $v_i=v$. Put $k=\sum_v\nu(S_v)$ and $C=\sum_v\tau(S_v)$. Taking all pairs of maximum packings gives $C\le3k$. Matching touching bases within each $S_v$ until no further match is possible leaves at most $k$ unmatched, so
$$
 C\le\min\{a,3k,\lfloor(a+k)/2\rfloor\}.
$$
The same $k$ counts a selection on which touching replacements have different added points. We claim
$$
 3\ell+j(k)\le m,\qquad j(0)=0,\quad j(1)=1,\quad
 j(k)=1+\lceil k/2\rceil\quad(k\ge2).
$$

For completeness, adapt the [witness argument](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/paper.tex#L142-L251) directly to that selection. Join two indices if their replacements touch and a witness row touches both original rows while avoiding both replacements. On such an edge the bases meet in exactly one point $x$, with $v_i\in F_j,v_j\in F_i$. Indeed two common base points would require a cross inclusion to make the replacements touch, violating privacy. The original rows meet in exactly two points by packing and the witness. Neither $a_i\in F_j$ nor $a_j\in F_i$ is possible by privacy, hence $a_i=a_j$. For fixed $i,x$, the other row contains the triple $a_i v_i x$, so the degree is at most three. A witness contains $a_i,x$ and one further point from each row. It cannot contain $v_j$ since it would touch the replacement at $j$. Thus $U_i-v_j$ covers it.

The larger side of a maximum cut induces a matching and isolates. Adding one vertex from the other side if needed makes at most one cycle, since two cycles would require four neighbours. Select $j(k)$ vertices there and orient each component towards a root or cyclically around its unique cycle with trees directed inwards. Each vertex has outdegree at most one. At a selected index choose $h_i=v_j$ for an outgoing edge or any $h_i\in F_i$ if there is none. Buy $F_i$, $U_i-h_i$ and $\{a_i,h_i,v_i\}$. These cover the row, the replacement and every row touching both. Buy only the base of each of the $\ell$ long books and all four labels of every other unselected row.

An escaping row $T$ would touch at most four packing rows, one per label. At touched selected rows use their replacements. They avoid $T$ and one another, since a conflict would have $T$ as a witness already covered at the tail. At each touched long book choose a replacement greedily. Its base has two points of $T$ and one outside. Only one option can touch $T$ since the original row itself is excluded. Each previously chosen replacement has two points inside $T$ and two outside, and meets this base in at most two points by privacy. It forbids an additional option only if it meets the base twice. If the common points include the outside point, only one other outside point is possible. If both are inside, the outside point of the previous **original** row is unusable. Adding it would meet that row on the two inside points and this third point, violating privacy. Again there is at most one prohibition. At most four options are forbidden, leaving one of the five. The replacements and $T$ enlarge the packing. This proves the claimed saving by comparing the cost $4m-3\ell-j(k)$ with $3m$.

**Total cost.** Each member of $A_v$ lifts to a private replacement adding $v$. It touches no packing row through $v$, and its unique face avoiding $v$ belongs to at most one packing row. Maximality forces such a contact. The $s$ rows cost at most two each across these covers. Indeed their replacements either all add the same point, in which case two disjoint pairs of the row cover all bases, or make two additions through one base. This follows by pairwise touching. A clean book contributes at most $n-4$ replacements and saves two in $B_v$. An unclean book contributes at most $n-6$ by the two excluded outside points of another packing row. A short book contributes at most four. Summing with $\sum d_v=4m$ gives
$$
 \sum B_v\le12m+4b+(n-10)\ell+2s+C
 \le14m+(n-10)\ell-\mathbf1_{a>0}-z .
$$
For the second inequality use $C\le a$ and $3b+s+\mathbf1_{a>0}\le m$. Since $\ell\le b\le7$, this yields $23n\le322+7(n-10)$ and $n\le15$. At $n=14$ equality in the upper bound 350 would force $m=23$, $b=\ell=7$, $a=z=0$, contradicting $3b+s\le m$. Hence $\sum(p_v-11)\le\lfloor(349-322)/2\rfloor=13$ there.

The [formal calculation](formal/HereditaryLedger.lean) with the full price constraints gives the stronger upper bound 342 at $n=14$ and hence excess at most ten. The weaker bound above suffices for SL.

At $n=15$ necessarily $m=23$. Every maximum packing gives $\sum B_v\le348$.

* For $\ell\le5$ the bound is 347. For $\ell=7$ one has $b=7,k\le2$. If $a>0$ then $s\le1$ and $C\le6$, giving $276+63+2+6=347$. Otherwise $s\le2,C=0$.
* For $\ell=6$ one has $k\le8$. When $a>0$, the bounds at $b=6,7$ are respectively $330+2s+\lfloor(25-s)/2\rfloor$ with $s\le4$ and $334+2s+\lfloor(24-s)/2\rfloor$ with $s\le1$. These give at most 348 and 347. When $a=0$, use $C=0$ and $s\le23-3b$.

Some $v$ therefore has $t_v=23,p_v=11$. Lift a maximum packing $Q$ of this link. Its neighbourhood costs at most $11+23$ labels. The remainder avoids $v$ and has packing number at most twelve. **Heredity here** excludes a packing number at most eleven, since $11+23+3\cdot11<69$. Extend the lifted packing by twelve remaining rows. For this new maximum packing $d_v=11,P_v=Q,A_v=\varnothing$. Thus $23\le33-3c_v$ and $B_v\ge27$. With fourteen other terms at least 23 this makes 349, a contradiction.

We are left with $12\le n\le14$. All hypotheses of SL have now been verified. The [packings on 12, 13 and 14 points](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/nine.tex#L441-L474) have sizes $D_n=51,65,91$. On twelve points take two six-sets, combine edges of equal colour in one-factorizations of their complete graphs, and add in each six-set the complements of the three edges of a fixed colour. On fourteen points the cited thirteen starters and their even translates form a packing of 91. Removing one point leaves 65. Averaging the number of rows of a uniformly permuted packing that belong to $G$ gives $D_n|G|/\binom n4\le23$. In order of increasing $n$, the lower bounds on $4|G|=\sum_v |L_v|$ are $936,1014,1022$, whereas the upper bounds $4\lfloor23\binom n4/D_n\rfloor$ are $892,1012,1012$. This contradiction proves claim 1.

The [averaging proof](formal/HereditaryMean.lean) sums the overlap over all permutations. By transitivity on four-sets, every possible row has the same number of hits. The all-rows sum for a fixed permutation is the size of the family. For the design, each summand counts a packing inside the family. Cancelling the positive number of permutations gives the inequality. The [kernel checks](formal/HereditaryDesigns.lean) include the rows and all their pairwise intersections.

## 4. The extra unit

Let $F$ be any inclusion-minimal violation, with no lower bound on $m=\nu(F)$. Every proper subfamily satisfies the inequality, as does each of its subfamilies. An active label occurring once would allow its row and all neighbours to be covered for three, with the remaining cost at most $3(m-1)$. Thus every active label occurs at least twice.

Take a nonempty $j$-packing $Q$ in $T=L_v(F)$ and delete its lifts and all their neighbours. Write $H$ for the untouched family. Covering $N_T(Q)$ for $2j$ pairs would cost $3j$ after lifting and paying for $Q$. Minimality then gives a total at most $3j+3(m-j)=3m$, a contradiction.

Now suppose $m-j\le23$ and that $2j+1$ pairs suffice. Since $\tau(F)\ge3m+1$,
$$
 3(m-j)=3m+1-(3j+1)\le\tau(H)\le3\nu(H)\le3(m-j).
$$
The equality of the endpoints gives both $\nu(H)=m-j$ and $\tau(H)=3\nu(H)$. All subfamilies of $H$ satisfy the inequality because $H$ is proper in $F$. Thus **claim 1 applies**, even when $H$ is empty. The remainder is a system of $m-j$ blocks, packing adds exactly, and label multiplicity provides all the alternatives. Applying P gives a block system or a strict saving in $F$, both impossible. This proves claim 2.

For $m\le24$, choose any row, one point $v$ in it and the singleton packing of its opposite triple. Here $m-1\le23$. The three pairs of this triple cover its outside neighbours, contradicting the required cost of at least four. Any violation through 24 contains an inclusion-minimal violation through 24, so none exists. Every equality example through 23 is now hereditarily tight. Claim 1 and additivity on blocks give claim 3.

The subsequent estimates in §§27–41 and the other reductions are outside this note.

Javi Lopez coordinated this follow-up. OpenAI Codex (Astra) assisted with the arguments, Lean proofs and finite checks. The credits in the source papers apply here as well.
