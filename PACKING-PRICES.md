# Packing prices for an arbitrary maximum packing

Erdős 719 · 4zz7qr · Input B

This note proves [the three estimates B in the hereditary equality argument](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/HEREDITARY-EQUALITY.md#L64-L76). They give [§23, (2)–(4) of *Tight families of four-sets and the bound through twenty-nine*](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/paper.tex#L804-L825). The proof works for every maximum packing, of any size. It uses no earlier covering theorem, point-link lemma or finite enumeration. The final section gives two optional checks of the local choices.

## 1. Statement

Let $G$ be a finite family of distinct four-sets, called rows. A label is a triple. Two rows touch if they share a label. A packing consists of pairwise non-touching rows. Write $\tau(G)$ for the minimum number of labels needed so that every row contains at least one of them. For families of triples, use the same definitions with pairs in place of labels. In set expressions $-x$ removes a point and $+y$ adds one.

Fix **any** maximum packing $M$ in $G$, of size $m$. A private replacement at $U\in M$ is a row of $G\setminus M$ touching $U$ and no other row of $M$. A book is a packed row $H+d$ with at least three private replacements through the same triple $H$. Its base is $H$ and its tip is $d$. It is clean if no other packed row contains two points of $H$. Let $b$ count books. Among the remaining packed rows let $s,a,z$ count those with at least two, exactly one, and zero private replacements, respectively.

For a point $v$, let $L_v$ be the family of triples $T$ with $v\notin T$ and $T+v\in G$. The $d_v$ members of $M$ containing $v$ project to a packing $P_v$ of triples on deleting $v$. Let $c_v$ count clean books with tip $v$, and let $A_v$ consist of the triples of $L_v$ sharing no pair with any member of $P_v$.

**Packing estimates.** With this same $M$ throughout,

$$
\begin{aligned}
 \tau(G)&\le 4m-3b-s-\mathbf{1}_{a>0},\\
 \tau(L_v)&\le B_v:=3d_v-2c_v+\tau(A_v),\\
 \tau(L_v\setminus P_v)&\le 3d_v-3c_v+\tau(A_v).
\end{aligned}
$$

The last line deletes just the projected triples. The first line gives $3b+s+\mathbf{1}_{a>0}\le m$ if $\tau(G)\ge3m$, and strengthens to $3b+s+\mathbf{1}_{a>0}\le m-1$ if $\tau(G)>3m$.

## 2. Covering the packed rows and their private replacements

The cover combines [Lemma 6, §10 of *Pair covers of triples and triple covers of four-sets*](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/paper.tex#L483-L521) with [the extra saving in *Packing eight triples and sixteen four-sets*, §6](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/eight.tex#L302-L315).

Two private replacements at the same $U$ must touch, since otherwise together they could replace $U$ and enlarge $M$. Write each private replacement as $U-i+x$ with $i\in U$ and $x\notin U$. Two distinct such rows $U-i+x,U-j+y$ touch exactly when $i=j$ or $x=y$. Thus either the omission is common, or two omissions differ and the same added point is forced for every replacement by comparison with those two. In particular every private replacement of a book contains its base, and the base is unique.

Use the following labels.

* **Book $H+d$.** Take only $H$.
* **Different omissions.** At a row counted by $s$ with private replacements $U-i+x,U-j+x$ for $i\ne j$, take $U-i,U-j,\{i,j,x\}$. These cover every four-subset of $U+x$. A row touching $U$ and $U-i+x$ either contains their common triple or lies in their union, since two distinct triples of a four-set have that four-set as their union. The same holds for $j$. Thus an uncovered row touching $U$ avoids both indicated replacements.
* **Exactly two through a base.** The remaining packed rows counted by $s$ have the form $U=H+d$ with exactly two private replacements $H+e,H+f$. If a packed row consists of $\{d,e,f\}$ and a point of $H$, let $h$ be that point. Such a row is unique because packed rows cannot share a triple. Otherwise choose any $h\in H$. Take $H$ and the two labels $U-i$ for $i\in H\setminus\{h\}$.
* **A single saving.** If $a>0$, select just one of the rows counted by $a$, say $U=H+d$ with sole private replacement $H+e$. Choose $h\in H$ and take $H,U-h,\{d,e,h\}$. These cover every four-subset of $U+e$ and every row through $H$. Thus an uncovered row touching $U$ avoids $H+e$.
* **All other packed rows.** Take all four labels of the row.

Every packed row and every private replacement is covered. Relative to four labels per packed row, the savings are three per book, one per $s$-row and one if $a>0$. Repeated labels can only help.

## 3. What an uncovered row would allow

Suppose $T\in G$ escapes. It touches some packed row by maximality, and at least two since it is not private. List all the packed rows touching it as $U_i=T-x_i+y_i$ with $x_i\in T$ and $y_i\notin T$. The $x_i$ are distinct, as are the $y_i$, since either repetition gives a shared triple. There are at most four positions.

An option at $i$ is a private replacement of $U_i$ avoiding $T$, meaning that it shares no triple with $T$. It necessarily has the form

$$
 R_i=(T\setminus\{x_i,q_i\})\cup\{y_i,w_i\},
 \qquad q_i\in T\setminus\{x_i\},\quad w_i\notin T\cup\{y_i\}.
$$

Indeed omitting $y_i$ or adding $x_i$ would make it touch $T$. Use the code $(w_i,q_i)$. Two options at one position agree in a coordinate by §2. Privacy forbids $(w_i,q_i)=(y_j,x_j)$ for $j\ne i$, as this would give three points of $U_j$.

Two options at distinct positions conflict, meaning that they touch, precisely in one of the following ways.

$$
\begin{array}{ll}
 \mathrm{I}  & w_i=w_j,\quad q_i=x_j,\quad q_j=x_i,\\
 \mathrm{II} & w_i=y_j,\quad w_j=y_i,\quad q_i=q_j.
\end{array}
$$

If the options share both points inside $T$, their omitted pairs coincide. Privacy then excludes $w_i=y_j$ and $w_j=y_i$, leaving I. Otherwise a conflict requires the two exterior pairs to coincide, forcing $w_i=y_j,w_j=y_i$. Privacy now excludes $q_i=x_j,q_j=x_i$, so sharing an interior point requires $q_i=q_j$. For fixed $i$ and $(w_i,q_i)$, rule I determines $j$ from $x_j=q_i$ and then determines its code. Rule II does the same starting from $y_j=w_i$. Thus each rule blocks at most one option across all other positions.

At a book, at most one private replacement touches $T$. Indeed $T$ does not contain the paid base and meets the packed row in its tip and two base points, so the one point of $T$ outside the row is the only possible addition causing a contact. At least two options remain. Different omissions also supply two options by §2.

**The forced choice in the two-replacement case.** For $U=H+d$ with replacements $H+e,H+f$, our local choice includes every face of $U$ except $U-h$. Hence $T=U-h+x$ with $x\notin U$. Both replacements are options unless $x=e$ or $f$. After interchanging $e,f$ if necessary, let $x=e$. The sole option $H+f$ has code $(f,d)$, with $x_i=e$ and $y_i=h$.

* Rule I would require $x_j=d$. But $U_j$ would then contain $T-d$, a triple of $H+e$, violating privacy.
* Rule II would require $y_j=f$. Distinctness excludes $x_j=e$, and the preceding privacy argument excludes $x_j=d$. Thus $x_j$ must be in $H\setminus\{h\}$. This makes $U_j$ consist of $d,e,f$ and a point of $H$ different from $h$, contrary to the choice of $h$.

Fix all such isolated options and remove their positions. None can conflict with any option at another position. Keep two options at each remaining position, except that the selected row with one private replacement, if present, supplies a singleton.

## 4. Simultaneous choice

Here is the [choice argument of Lemma 6, §11](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/paper.tex#L534-L582), including the singleton case. We choose one option at each position with no conflict. Induct on the number of positions, the empty case being immediate. If there is no singleton, discard one option at one position. Fix the singleton at $A$. If it blocks at most one option, delete that option if present and apply induction to the remaining positions. At most one singleton remains.

If it blocks two options, one conflict uses each rule. Write $(B,C)$ for $(y_B,x_C)$. The singleton at $A$ has code $(B,C)$ and blocks $(A,C)$ at $B$ by II and $(B,A)$ at $C$ by I. These are three distinct positions by privacy. At $B$ and $C$ the surviving options must each share one coordinate with the blocked option there. In the table $V,W$ denote exterior values outside $\{y_A,y_B,y_C\}$ and $X,Y$ interior values outside $\{x_A,x_B,x_C\}$. For example, the survivor $(V,C)$ at $B$ has $V\ne y_A$ by distinctness, $V\ne y_B$ by the definition of an option and $V\ne y_C$ by privacy. It could conflict at $D$ only by II, which would require $V=y_D$ and code $(B,C)$ there. Rules I and II give the other entries in the same way.

| Position | Surviving code | Only code it could block at a fourth position $D$ |
|---|---|---|
| $B$ | $(V,C)$ | $(B,C)$ if $V=y_D$ |
| $B$ | $(A,X)$ | $(A,B)$ if $X=x_D$ |
| $C$ | $(W,A)$ | $(C,A)$ if $W=y_D$ |
| $C$ | $(B,Y)$ | $(B,C)$ if $Y=x_D$ |

The two survivors cannot conflict. Rule I would require the second coordinate at $C$ to be $x_B$, and II would require the first coordinate at $B$ to be $y_C$. Neither occurs. Of the three distinct codes in the last column, no two agree in either coordinate. The two options at $D$ must agree in a coordinate, so at least one is free. This settles the last case.

Replace the touched rows by the chosen options, including the isolated choices, and add $T$. Privacy keeps all untouched packed rows available. The resulting packing has $m+1$ rows, a contradiction. This proves the first estimate.

## 5. The two link estimates

Follow [*Packing eight triples and sixteen four-sets*, §5, (1)](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/eight.tex#L256-L299). Fix $v$. Cover $A_v$ optimally and take all three pairs of every projection except the $c_v$ clean bases. This costs at most $\tau(A_v)+3(d_v-c_v)$ pairs.

Suppose a triple $S\in L_v\setminus P_v$ escapes. Since $S\notin A_v$, it shares a pair with a clean base $H$. A packed row avoiding $v$ and touching $T=S+v$ would contain $S$, contrary to cleanliness of $H$. Every packed row touching $T$ therefore has the form $H_i+v$ with an omitted clean base $H_i=S-x_i+y_i$. Once again the $x_i$ are distinct and the $y_i$ are distinct. There are at most three positions since $x_i\in S$.

Keep two private replacements $H_i+w_i$ with $w_i\notin T$ at each position. There are at least three replacements, of which only one could add $x_i$. Choices at two positions share exactly one point in $S$. To touch they must have $w_i=y_j$ and $w_j=y_i$. Under independent uniform choices from the two options per position, each pair has conflict probability at most $1/4$. The probability of any conflict is at most $3/4$. A conflict-free choice together with $T$ again enlarges $M$.

Thus the proposed pairs cover $L_v\setminus P_v$. Adding one pair per omitted base covers all of $L_v$ and costs at most $\tau(A_v)+3d_v-2c_v$. This proves both estimates.

## 6. Use in the hereditary reduction

The prices $B_v$ may change when $M$ changes. If $M$ contains the lifts through $v$ of a maximum link packing $Q$, then $P_v=Q$, since any additional projection would enlarge $Q$. Also $A_v$ is empty by maximality of $Q$. Hence $B_v=3\lvert Q\rvert-2c_v$ and $\tau(L_v\setminus Q)\le3\lvert Q\rvert-3c_v$. This explains the two different coefficients in [the extension at order fifteen](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/paper.tex#L889-L901) and [the use after changing packings in §27](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/paper.tex#L972-L990).

These are the mathematical bounds for the `price` and `clean` fields of [the Lean profile](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/formal/HereditaryProfile.lean#L14-L25). The [total field](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/formal/HereditaryLedger.lean#L17-L21) also uses the [witness and summation arguments](https://github.com/Javilop/erdos-719-tight-families/blob/3d7acc5b7375f7377ba5d0177e4195108b1b6ea6/HEREDITARY-EQUALITY.md#L78-L99). Those arguments are separate from B. The estimates themselves and their use in the later sections remain written arguments.

## 7. Optional checks

**Direct check with four-sets.** Run [b_check.py](b_check.py) with `python3 -B b_check.py` under Python 3.10 or later. It uses only the standard library. The test constructs **actual four-sets** and compares their intersections. It takes neither the conflict rules nor the table in §4 as input.

For §4, relabel the remaining $t$ positions so that $T=\{0,1,2,3\}$ and $U_i=T-i+(4+i)$ for $0\le i<t$. One may fix the singleton at position zero, creating it by discarding one option if necessary. There are $2t-1$ retained options, each adding just one point to a packed row. Thus $2t-1$ fresh names beyond $T$ and the $t$ exterior points suffice, even when some exterior points from discarded positions occur. Ignoring untouched packed rows only enlarges the test. For each tuple of lists except the last, the checker takes the union of the final options compatible with some valid choice from those lists. It tests that **every** possible last list meets that union.

| Positions $t$ | Options per position | Tuples of lists in §4 | Tuples in §5 | Minimum successful choices in §5 |
|---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 1 | 2 of 2 |
| 2 | 11 | 275 | 100 | 3 of 4 |
| 3 | 19 | 87,856 | 21,952 | 2 of 8 |
| 4 | 27 | 62,099,136 | — | — |

The second column concerns §4. For a count check, put $f=2t-1$. There are $3f+2(t-1)$ options and

$$
 (t-1)\binom{f+t-2}{2}+(4-t)\binom{f+t-1}{2}+3f+(t-1)
$$

touching pairs per position. The first two terms count equal omissions and the last two equal additions. Multiply the number of singleton options by the number of touching pairs raised to the power $t-1$ to get the third column. For §5 take $v=3$ and allow $2t$ fresh points. This gives $3t-1$ possible additions at each position. The checker tries every two-element list there and counts all successful choices.

For the forced choice in §3, nine names suffice for $U$, two additions, the new point of $T$, one further packed row touching $T$, and one replacement of that row. For a fixed $h$ there are two choices of the added point of $T$, two possible omissions in the other packed row, and three choices of its exterior point after the rule for $h$. Each resulting row has $3\cdot4-1=11$ candidate replacements after excluding the one that violates privacy at $U$. The checker therefore makes $3\cdot2\cdot2\cdot3\cdot11=396$ comparisons.
Two controls illustrate the restrictions. Write strings of digits for sets of points.

* Two unrestricted singletons can clash. For $T=0123$ and packed rows $1234,0235$, the respective options $2346,2356$ avoid $T$ but share $236$.
* The choice of $h$ in §2 matters. Take packed rows $0123,1345$ with private replacements $0124,0125$ at the first and $0145$ at the second, and add $T=1234$. The two specified packed rows form a maximum packing of this six-row family. At the second row take $h=1$. At the first, choosing $h=0$ would leave $T$ uncovered with conflicting alternatives $0125,0145$. The prescribed $h=1$ buys $123$ and covers $T$.

**Code argument in Lean.** [BChoice.lean](BChoice.lean) checks the simultaneous choice step with Lean 4.36.0 and its standard library. Run `lean -j1 -DwarningAsError=true BChoice.lean`. Label $x_i$ and $y_i$ by the same index $i$ on the two sides. Give all unindexed points fresh distinct names. In a valid code neither coordinate is $i$, and the two coordinates are unequal by privacy and the naming convention. The function `shared` counts coincidences between the two omitted pairs inside $T$ and between the two exterior pairs. Two omitted pairs in a four-set have intersection of the same size as their complements.

The lemmas `pair_iff_shared` and `clash_iff_shared` check the two intersection criteria. Then `chooseTwo`, `chooseThree` and `chooseFour` give compatible selections for a singleton and one, two or three two-element lists, respectively. The final theorem [`chooseByIntersection`](BChoice.lean#L200-L212) states the four-position conclusion directly with all six intersection sizes at most two. The passage from a packing to the code hypotheses and the cover estimates are outside this Lean file.

This note follows the cited proofs by Javi Lopez. OpenAI Codex (Astra) assisted with the exposition, Lean argument and local checks.
