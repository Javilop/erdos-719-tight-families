# Fixed choices in the point-link lemma

Javi Lopez · Erdős #719 · [4zz7qr](https://erdosproblemaday.com/submission/4zz7qr) · 29 December 2026

This gives a separate check of [§§9–10](https://github.com/Javilop/erdos-719-tight-families/blob/06947263235e923b8263574f13aaa1bca275c769/paper.tex#L322-L393) and [§§13–20](https://github.com/Javilop/erdos-719-tight-families/blob/06947263235e923b8263574f13aaa1bca275c769/paper.tex#L464-L743) of the point-link lemma P. There is one change of strategy. **Every C exposure is fixed before sampling any simple choice.** In a D–C pair with two crossings we allow cost $1/3$. A second chance of buying each of two markers pays for the only tight configuration. This removes the conditional independence step of §16 and the triangle table of §17. No limit on the packing number is used.

## Setup and inputs

Rows are four-sets, labels are triples and touching means sharing a label. A block consists of the five rows on a five-set $W$. Two distinct block supports in the remainder intersect in at most two points. With $U_i=z+q_i$ a nonempty packing through $z$, let $X_i$ be the nonempty set of tips $x$ outside $U_i$ with $q_i+x$ a row. Deleting the packing and everything touching it leaves $b$ blocks and $\nu=|I|+b$. We prove that either $G$ is a block system or $\tau<3\nu$. Pay three labels per index and three per block, counting copies separately until savings are applied. In a block one can prescribe any two distinct labels in a three-label cover. Their complementary edges cover at least three points and one further edge suffices.

Here are the inputs from [§§3–8](paper.tex#L106-L321) and [§§11–12](paper.tex#L394-L463), so that the scope of the check is explicit.

* A simple index has one tip $x$. For an omission $o_i\in q_i$ buy its marker $(q_i+x)-o_i$ and the two labels $z+p$ for pairs $p$ of $q_i$ containing $o_i$. A long index has at least two tips and normally buys $q_i$ and two pair labels. This covers the packing and its alternatives. A row $z+t$ has owners with $|t\cap q_i|=2$. A simple owner with tip in $t$ always covers the row. For other rows, options are $Y_i=X_i\setminus t$.
* Two owners are reciprocal if each has as its only option the other's extra point. There are at least two owners, and with just two they are reciprocal. Section 8 pays simple reciprocal rows in expectation out of duplicate markers. Omissions at simple indices are uniform, independent across groups and pairwise independent within each group. Each nontrivial group consists of three indices with a common possible marker. Their three different tips form that marker. Three simple owners of an external row are jointly independent.
* With three owners and no reciprocal pair write $t=abc$, $q_i=bcu$, $q_j=acv$, $q_k=abw$. The extras are $u,v,w$. In a star the centre $i$ has options $v,w$ and the two supports each have only $u$. In type 0 a block contains $t$ and all the tips. In type $k$ a block $W=abuvl$ has supports $i,j$ and anchor $k$. Interchange the names for other centres and anchors.
* In type $k$ all choices without clashes are obstructed by this same $W$. A clash means two owners using one another's extras. Options in such a choice lie in $W$. The support options inside are in $\{v,l\}$ and $\{u,l\}$, respectively. Choices $(v,l),(l,u),(l,l)$ exclude anchor options $v,u,l$, respectively, by common contact. At most one support is exceptional (D). If it is $i$, the only tip outside $W$ is $w$, there is an option inside, and $Y_k=\{u\}$. Ordinary supports have all tips in $W$.
* For a long index without an arrow, if a block contains a pair of its triple and all its tips, the pair and block are unique. Such an index is C there. Buy the fixed pair label. Sections 11–12 allow three-tip indices also to meet the remaining centre and anchor demands. In particular a three-tip index with a fixed pair has no such outstanding demands off that pair. An uncovered long anchor after these rules and the arrow rules below can only have tips $\{c,l\}$ in the notation above. Indeed, without $c$ the pair $ab$ is fixed, at least three tips are dealt with by §§11–12, and $c$ together with $u$ or $v$ gives an arrow.

## 1. Arrow payments

Write $i\to j$ for $q_i=brs,\ q_j=bxy,\ X_i=\{x,y\}$. The destination is unique because no two packing triples contain the same pair. The opposite pair is $rs$. A crossing has $t=bRX$, with $R\in\{r,s\}$ and $X\in\{x,y\}$.

Here is the list of uses of an arrow.

1. In a reciprocal pair, a long owner has its blocked tip and the other owner's extra as its tips. These lie together in the other triple. The row is a crossing. A long star support has the same property with the centre as destination.
2. At a star centre with an arrow the destination contains the two extras $v,w$ of the supports. Its shared point with $bcu$ cannot be $b$ or $c$, as that would repeat a pair of a support triple. Thus the centre pays by the opposite pair.
3. In type 0 the destination cannot be contained in $W$ because its packing row would touch a remaining block row. Since both tips are in $W$, the shared point is outside and the opposite pair pays. For a type-$k$ arrow anchor the same reasoning works if $c$ is absent from the tips. With tip $c$ the other tip $u$ or $v$ gives a crossing. With $c,l$ the shared point cannot be $a,b$ because $ac,bc$ are occupied. Again the pair is opposite.
4. An ordinary support $i$ with an arrow has both tips among $a,v,l$. Its shared point must be $c$, outside $W$, since otherwise the destination would lie in $W$. The destination contains at least one of $ca,cv$ and so is $j$. If $j$ is ordinary it cannot have an arrow back, by nonreciprocity. If $j$ is exceptional, both $i$ and $k$ have only option $v$. An inside choice at $j$ without a clash must then be $l$, and all three contacts contain $v$. Thus $j$ is ordinary and has no arrow.
5. For exceptional $i$, a long anchor has tips $c,u$ and points to $i$. With a simple anchor we retain the D charge even if $i$ has an arrow.

Buy $q_i,zrs$ at each arrow. When $j$ buys at least one of $zbx,zby$, the spare unit at $i$ supplies the other if necessary, covering all crossings. Any two pair labels at $j$ suffice for this premise. If $j$ points through a different point, its opposite label alone suffices. For mutual arrows use the two spare units to buy both $zbx,zby$ at one end. These cover the crossings in both directions. No topping-up purchase at a third index is needed to justify any of these rules.

**Nonmutual chain through the same point.** Suppose $i\to j\to h$ through $b$ and $h\ne i$. Write $R',X'$ for the unused members of the two pairs in a putative crossing $bRX$. The only option at $i$ is $X'$, the extra of $j$. Both tips of $j$ are outside $q_i\cup q_j$, since $q_h$ contains $b$ and repeats no pair. A reciprocal pair is impossible. A star would have centre $j$ and its pair would have to be opposite. Type 0 cannot admit $X'$ since its block would contain $q_j$. If the third owner is anchor, $i$ is an ordinary support because it has just one option. This contradicts item 4. If $j$ is anchor, its extra $X'$ is outside the block, impossible for the sole option of $i$. If $i$ is anchor, $j$ is ordinary since it lacks tip $R'$. The block contains $b$ and both tips of $j$, hence $q_h$, also impossible. Thus no such crossing occurs. The spare unit at $i$ is free.


## 2. Supports at one block

A pair inside $W$ belonging to a packing triple is a slot. Its third point is a tag outside $W$. Two slots with the same tag are disjoint, hence there are at most two and each determines the other if present. In type $k$ use slots $bu,av$ with tag $c$ and fifth point $l$.

Retain the potential crossings after the structural exclusions and the deterministic long-anchor rules. Do this before using any sampled coverage at simple indices. A simple ordinary support S has a tip in the other slot or at $l$. A long ordinary support without an arrow is C and has $l$ and at least one tip in the other slot. Otherwise its two tips in the other slot would force an arrow. A C buys its fixed pair label and one other pair label. Exposing $b$ means omitting $zbc$. Each C has just one fixed slot and hence at most one partner that can dictate this exposure. Elsewhere it could be D, whose own coverage we never count. No choice made below depends on a sampled omission.

* **C–C.** Choose the exposed endpoints $b,a$ so that the other endpoints $v,u$ are tips of $i,j$, respectively. Only $abc$ could remain. But $(v,l),(l,u),(l,l)$ then exclude every anchor option.
* **C–S.** If the S tip is in the C slot, expose that point. Any surviving crossing is internal. If the S tip is $l$, expose either endpoint. At most two crossings remain. An unpaid long anchor would need tips $c,l$, impossible by $(l,l)$. A simple anchor and simple support both miss with probability $1/9$.
* **S–S.** With both tips in the opposite slots every external crossing is reciprocal. With just one tip at $l$ there are at most two external crossings. Charge only for both simple supports missing, at most $2/9$ in total. With both tips at $l$, the anchor must again be simple if unpaid. Joint independence gives at most $4/27$ in total.
* **D–S and D–C.** Take $i$ exceptional. The extra $w$ is determined by $X_i\setminus W$. The residual anchor is simple of tip $u$ by item 5. Anchor edges $ab$ form a matching between the slots since all anchor triples contain $w$. Thus at most two crossings remain. For D–S, a tip $b$ makes the row internal and tip $u$ gives common contact at $u$ for every clash-free choice. The simple tip is $l$. Each crossing costs at most $1/9$ from the support and anchor. For D–C a single crossing can be avoided by exposing the other endpoint at C. If there are two, expose either endpoint **in advance**. The remaining crossing costs at most $1/3$ by its simple anchor alone.

Charge one additional label for each row that still needs it. The expectations above can be added without independence across rows. The C–C and C–S rules are symmetric under exchanging the names of the two slot positions, as are the D rules.

## 3. Fixed centres and the star calculation

For a two-tip centre $bcu$ without an arrow, let $v,w$ be its tips and $bc$ its omitted pair. Any unresolved star has supports $acv,abw$ with simple tip $u$ (allow the two orders of $v,w$). If some star has omissions $v,w$, buy $zbc$ once. If some star has omissions $a,a$, its purchased markers $cuv,buw$ cover the two alternatives, so release $bcu$. The centre row stays covered by its pair labels. This release deletes only its own budgeted copy.

These two events have the same probability. Each support with endpoint $c$ or $b$ determines its star. Its outside point $a$ and its one point in $\{v,w\}$ are fixed, and the other triple is then prescribed. All these supports share tip $u$, so at most one belongs to any coupled group. Their independent choices admit a bijection interchanging the outside omission with the omission in $\{v,w\}$ at every support. Since the centre omission was fixed in advance, the calculation is unconditional. There is no cost in expectation. Choices and releases at different centres need not be independent.

## 4. Paying the larger D–C charge

In one block let $M$ count distinct possible markers from simple slots tipped inside $W$. Let $g$ count charged C–S, S–S and D–S pairs, $h$ count D–C pairs with two crossings, and $f$ count residual type 0 rows on three simple owners. In units of $1/27$ the cost is at most
$$
6g+9h+f .
$$

Each pair counted by $g$ has a simple slot tipped at $l$. Its possible marker in $W$ is the complement of the opposite slot, so these $g$ markers are distinct and $g\le\min(M,5)$. A pair counted by $h$ uses a D slot and C slot and also two anchor slots. These four edges are a four-cycle. The two anchor slots have common tag $w$ and are simple with tips in one another's slots, so their pair has no charge. The tips recover the D edge and the remaining endpoints give the C edge. Consequently two different cycles have disjoint edges, and their edges cannot occur in a $g$ pair. The complement of one cycle in the five-set consists of a four-edge star and a matching of size two. It contains no four-cycle, and every further pair uses a matching edge. Hence $h\le1$ and $h=1$ implies $g\le2$. The anchor markers are the D slot extended by either endpoint of C. They give $M\ge2$ if $h=1$.

A residual type 0 triangle $t$ is not a possible marker, since that would make it internal. Each of its three edges is in a possible marker. A marker containing two such edges equals $t$. Consequently $f=0$ for $M\le2$ and always $f\le10-M$. When $h=1$ and $M=3$, a triangle inside the cycle's four vertices uses the D or C edge, neither of which is simple. A triangle using the fifth point requires two different markers through it, but neither anchor marker contains it. Thus **$f=0$ also in this case**.

Select one representative per distinct marker. Their choices are jointly independent. If the representatives contained a whole coupled group, all its tips and hence its common marker would be in $W$. Each triple has only two points in $W$, forcing all three indices to realize that same marker there. The representatives therefore include at most two from any group. With $B$ successful representatives, the block saves at least $\min(2,B)$ purchases in addition to the copies saved at duplicate markers. A marker belongs to at most one block. The ordinary lower bound in our units is
$$
S(M)=27\,\mathbb E\min(2,\operatorname{Bin}(M,1/3))
=27\left(2-2(2/3)^M-\frac{M}{3}(2/3)^{M-1}\right).
$$

| $M$ | $h=0$ cost at most | $h=1$ cost at most | $S(M)$ |
|---|---:|---:|---:|
| 1 | 6 | impossible | 9 |
| 2 | 12 | 15 if $g\le1$, 21 if $g=2$ | 18 |
| 3 | 25 | 21 | 26 |
| 4 | 30 | 27 | $98/3$ |
| at least 5 | 35 | 26 | at least 38 |

**The remaining cell $M=2,h=1,g=2$.** The two different markers supplied by the $g$ pairs must be the two anchor markers. Each has a second representative outside the cycle. For each marker the two representatives are pairwise independent, so its probability of being available is at least $1-(2/3)^2=5/9$. Both distinct labels can be used if available. By linearity the saving is at least $27\cdot 2\cdot5/9=30$, exceeding 21. No independence between the two availability events is needed.

This proves a saving of at least $1/27$ in expectation at every block with $M>0$. At $M=0$ all three charges vanish. One strict saving anywhere suffices because the number of labels is integral.


## 5. When no block yields a marker

Assume $M=0$ everywhere. In type 0 all owners are long. In type $k$ a simple anchor or ordinary simple support would supply a marker. A D support has two different tips, one inside and one outside. Its long anchor pays by a crossing. Thus type $k$ is paid by arrows or by ordinary C–C choices. Two three-tip C supports together are impossible because both have the opposite slot and $l$ among their tips, excluding every anchor option.

For a fixed omitted pair of a two-tip centre there are at most two stars to charge directly. At one endpoint the support contains one of the two tips of the centre, determining it by uniqueness of a pair in the packing. It determines the star. At a three-tip centre a support contains the endpoint and two of its three tips. Two candidates would share a pair. The two supports determine the star since the intersection of their two tip pairs specifies the remaining point of $t$. More tips preclude a star. With simple supports the direct charge per omitted pair is therefore at most $2/9$.

* If a two-tip C exists, prescribe its fixed pair extended by each tip as the two labels in its block cover. Release its own $q_i$, retain its two pair labels and its fixed exposure, and replace the star calculation there by the direct charge. The saving is at least $1-2/9$.
* Otherwise distinguish a three-tip C if one exists, else any long index without an arrow. Changing its bought pairs cannot break a support payment. D is covered by the anchor and an ordinary unpaid pair of supports would require two three-tip C indices. As anchor the distinguished index cannot be needed either. For a three-tip C an anchor demand would put two tips and a pair inside the obstruction block. This block and the fixed block share at least one pair endpoint and two tips, hence coincide. All three tips would then be inside, contradicting the two-option bound. If there is no C, type $k$ with two ordinary supports would require two arrows, excluded by item 4. In type 0 the other owners still pay. If no arrow points here, keep $q_i$ and one pair label. Saving one costs at most $4/9$ for the two omitted pairs. If an arrow points here through $b$, keep both pair labels through $b$ and $q_i$. The incoming arrow saves its spare unit, and the risk at this index is at most $2/9$. Every other incoming arrow still sees at least one of its two desired labels.
* Now all long indices have arrows. An arrow to a simple index saves its spare unit with probability $1/3$ when the shared point is omitted at the destination. Otherwise, when all arrows lead to arrows, type $k$ is impossible. There is an ordinary support and item 4 excludes such a destination. Each nonmutual arrow saves its spare unit. Here crossings occur only in reciprocal pairs or at a long star support. A reciprocal pair of long indices is mutual, and a long star support can point only to a centre whose pair is opposite, so that centre already pays the star. A reciprocal pair with a simple index would have an arrow to a simple index. Thus the opposite labels, together with the two extra purchases at each mutual pair, suffice.
* If all arrows are mutual and some exist, drop the opposite label at one end. The other owners pay type 0. A star centred there has simple supports. Any long support would point there and have to be its mutual partner. The partner contains both support extras, whereas a support contains only its own. Pay at most $2/9$ directly. The crossing labels for the mutual pair are unchanged.

If all indices are simple, each external row has a reciprocal pair. When such an edge exists, fix the two endpoint choices giving the same marker. They pay the row and save one copy. At either endpoint only one other edge can be at risk. Indeed, the incident edges use distinct shared points and a risky one can use neither the omission itself nor the point shared by the fixed edge. The former would be covered by the pair label and the latter already determines the fixed neighbour.

At every other vertex take a risk-free choice when possible. A vertex with none has degree three, one different risk per choice. Assign these vertices distinct incident edges, forbidding the at most two edges at risk from the fixed pair. For a subset of one or two such vertices the original number of incident edges is at least three or five. For $s\ge3$ vertices it is at least $\lceil3s/2\rceil\ge s+2$. Hall's theorem thus applies after the exclusions. Make the choices risking the assigned edges. No edge is at risk from both ends. The fixed duplicate strictly saves.

If there are no reciprocal edges, assign each internal row to a certifying simple index. With its packing row and alternative, each group is a subset of one block. Up to four rows there can be covered in pairs by two labels. If all groups are full blocks, a shared triple between any two blocks, including the remainder, saves one by prescribing it in both covers. Without such a triple the family is a block system. This finishes P.

## Independent finite checks

Run `python3 -IBS -O point_fixed.py`. The script uses no prior programs, outputs or external packages. The proof above accounts for unbounded families. These are local cross-checks.

* For a nonmutual chain take packing triples $brs,bxy,buv$ and crossing $brx$. A third owner, if present, is $rxw$ where its extra may be $u,v$ or fresh. Retain one arbitrary option there, including a possible fresh tip. For each of the two middle choices, test clashes and all five possible rows of every permitted block. Five filler names suffice for a single block. When comparing two different blocks it is enough to allow them to share at most two points, with the same block also allowed. This checks 14 profiles and 26 insertions.
* The slot enumeration fixes the two support edges and tries every tip set of the given kinds and every residual anchor. A crossing survives only if every clash-free choice blocks every row of the prescribed block. The test allows every matching of D crossings. There are 69 tip profiles and 67 D–C schedules, including the empty matching for each D–C profile.
* The geometry check covers all 15 cycle edge sets, the two-marker and three-marker exclusions and all pairs of prescribed block labels. The 77 arithmetic cells use fractions throughout. The least guaranteed surplus in the table is one unit of $1/27$. The two-star involution gives 17 purchases and 17 releases on 81 choices.
* Four negative controls remove the retained destination constraint, expose the wrong C endpoint, discard the second representatives in the exceptional cell or add one cost unit. Each is rejected at its own check.

This is a written proof with finite tests. It uses no strict-case theorem, deletion bound or external classification of tight families. Javi Lopez directed the work. OpenAI Codex (Astra) developed this proof and checker.
