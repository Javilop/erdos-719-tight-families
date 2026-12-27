# 4zz7qr · Dependencies for §§21–41 and three shorter reductions

This note supplements the [26 December review](https://erdosproblemaday.com/submission/4zz7qr) and the [existing guide](https://github.com/Javilop/erdos-719-tight-families/blob/89b79a0500d1f0ed86148178b69891cee9b87d59/VERIFICATION-GUIDE-4zz7qr.md). Line numbers refer to [paper.tex at 08dab95](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.tex#L745-L1547), Git blob `b001dcded143870b3dc216783b0b7df35a67b850`. The paper labels sections and equations, with no global lemma numbers. We isolate the inputs used by the printed proof and give shorter arguments below. The three later supplements are not inputs to these reductions.

## Where the computation stops

The [local workflow](.github/workflows/verify.yml) runs verify.py and weights.cpp with controls. Its tables take earlier graph bounds as inputs. In particular the 52,365,623 order-eleven graphs through 22 edges belong to the separate [Twenty-three enumeration](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/graphs.txt). That enumeration is outside this repository's job. The [existing guide](VERIFICATION-GUIDE-4zz7qr.md) gives the full counts and commands. The reductions below distinguish which parts of those earlier arguments are still needed.

## Inputs by statement

| Input | Precisely what is imported | Where the paper uses it |
|---|---|---|
| P | [Point-link lemma, §2, L79–91](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.tex#L79-L91), proved in §§2–20. Deleting a nonempty packing through one point and its neighbours leaves blocks. The packing number adds, and each opposite triple admits an alternative. Then the original family is a block system or has a strict saving. | §21 L773–779 and §26 L945–952. The review left parts of §§9–10, 13–16 and 18–20 open. |
| B | [Eight §§5–6](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/eight.tex#L256-L315), especially its (1), and [Link-covers Lemma 6 with §11](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/paper.tex#L483-L582). The clean-book prices and a saving of one for a single private replacement are valid for any maximum packing. | §23 L815–825, (2)–(4). The estimates precede the cutoff argument in Eight. |
| T10 | [Through ten, Theorem 1](https://github.com/Javilop/erdos-719-twenty-one/blob/dcefb839b33b163effcc9dcff3b4b9c95b03f050/paper.tex#L59-L66), [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6). At packing number $p\le10$ **some** maximum packing $Q$ satisfies $\tau(T\setminus Q)\le2p$, deleting just its members. | §22 L786–790, §26 L954–962, §29 L1075–1079. The post-deletion bound is enough. |
| N9 | [Nine, Theorem 1](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.tex#L69-L71), [xhqdnr](https://erdosproblemaday.com/submission/xhqdnr). The **whole** triple family costs at most $2p$ for $p\le9$. | §23 L843–851, §25 L905–910, §26 L956–959, §27 L990–993, §29 L1073–1076. Below we remove the direct uses except in the inherited graph argument. |
| W | [Twenty-three §§3–6](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/paper.tex#L142-L244), [xc4676](https://erdosproblemaday.com/submission/xc4676). The tally of private arrivals and the witness-graph cover on a separated subset of single replacements. | §23 L827–841, §24 L854–866, §27 L990–994. For (5) the subset can be **any** separated subset. The same $k=\sum_v\nu(S_v)$ must enter (5) and (6). The extra-vertex construction starts from an induced matching plus isolates and creates at most one cycle since the extra vertex has degree at most three. |
| G | [Twenty-three §§8–13](https://github.com/Javilop/erdos-719-twenty-three/blob/3238a9e11fbb95e0701686da79fe67c9bad79853/paper.tex#L280-L503), with [Fourteen Lemmas 3–5](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.tex), especially Lemma 4 for the two 21s at order 12. | Three separate obligations. **G1** small links of sizes 11,12,13 have at least 78,78,73 triples under §25 L903–913, including (8) for full 13-point links. **G2** ordinary graph test and $w_p(q)$ at §29 L1051–1053 and §31 L1126–1154, including the graph of the residue. **G3** the five 12-point cut floors of Twenty-three §10 used in §38 L1403–1406. |
| D | [Nine §10 L441–474](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.tex#L441-L474). Packings on 12,13,14 points with 51,65,91 rows. | §25 L911–924 and §32 L1172–1176. The 91 rows cover every triple once since $4\cdot91=\binom{14}3$. The designs on 16 and 20 points are internal to §§32,36. |

The full through-23 inequality is cited in §22 L782–784 and §26 L930–933. Its use can be removed entirely by the first reduction below. The separate W and G inputs remain.

## Shorter links between the statements

**1. Hereditary equality first.** Prove §§21–25 for hereditarily tight families of packing number at most 23. Choose a nonblock member of this class with fewest rows. The remainders in §21 inherit the cutoff and all the subfamily inequalities, so its minimality arguments apply verbatim. Each subfamily used at L895 also has the required inequality by heredity. This gives the classification within the hereditary class.

For the inequality choose a smallest strict counterexample with $m\le29$, initially allowing every positive $m$. Every proper subfamily and all its subfamilies obey the inequality by minimality. At L945–952 a neighbourhood costing at most $2j+1$ with $j\ge m-23$ would leave a remainder of packing number at most $m-j\le23$, with cover cost at least $3(m-j)$. It must have packing number exactly $m-j$ and be hereditarily tight. Apply the classification just proved, then P, since an active label occurring once would allow a cost-three deletion. This proves the extra unit. For $m\le24$ set $j=1$. The three pairs of a triple cover all its neighbours, contradicting the extra unit. Thus $25\le m\le29$, within the range of §27. After proving the inequality, every equality example through 23 is hereditary. This ordering avoids assuming the global result of xc4676.

**2. A single deletion argument for §§26 and 29.** Use $T=L_v$ and $p=\nu(T)$. The basic neighbourhood test and T10 give $p\ge11$, then the extra unit gives $\tau(T)\ge2p+2$. Suppose deleting a packing of size $b$ and all its neighbours costs at most $2b+1$ pairs, including the packing. Necessarily $b<m-23\le6$. For the residue $R$, with $u=\nu(R)$, the trivial cover by all pairs of a maximum packing gives
$$
 3u\ge\tau(R)\ge 2p+1-2b,\qquad 3(b+u)\ge2p+1+b\ge24.
$$
Thus $b+u\ge8$. For **any** maximum packing $Q$ of $R$, a cover of $R\setminus Q$ by $2u$ pairs would contradict the extra unit on appending $Q$. Hence $\tau(R\setminus Q)\ge2u+1$ for every such $Q$, and T10 implies $u\ge11$. Taking $b=1$ yields $p\ge12$ at L956–962. Taking $b=1+j$ yields $j\le p-12$ and the exact maximum-packing hypothesis for G2 at L1066–1079.

**3. The support caps need only the elementary bound**
$$
 C\le\min\{3k,\lfloor(a+k)/2\rfloor\}.
$$
Use all pairs of maximum packings of the $S_v$ for the first bound and the same-tip matching at L843–846 for the second. In §24 the only special use of $2k$ is L880–881. When $\ell=7$ and $a>0$, (2) gives $s\le1$. Then $276+63+2+6=347$ suffices since $k\le2$. For $a=0$, $C=0$ and $s\le2$.

For §27 write $U=12m+4b+(n-10)\ell+2s+C$, the upper bound in L863. It suffices to maximize the numerical constraints at $m=29$, increasing $z$ if needed. If $a=0$, then $U\le404+(n-12)\ell$ with $\ell\le9$. If $a>0$, then $s\le27-3b$. At $\ell=9$ this gives $b=9,s=0,k\le1$ and $U\le387+9(n-10)$. For $\ell\le8$, (5) in the strict case gives $k\le54-6\ell$, also true for $k=1$. Using the second bound on $C$ and $a\le29-b-s$ yields
$$
 U\le403-b+(n-10)\ell+k/2\le430+(n-14)\ell.
$$
At $n=13,\ell\le6$ use $C\le a$ instead to get $U\le404+3\ell\le422$. These bounds imply the complete row $423,430,438,446,454,462$ at L999, independently of the finite maximization and of N9 for the same-tip price.

The following optional loop reproduces these six upper bounds under the relaxed inequalities above. It uses no graph tables.

~~~python
upper = [0] * 6
for b in range(10):
    for ell in range(b + 1):
        for s in range(29 - 3*b):
            for a in range(30 - b - s):
                if 3*b + s + (a > 0) > 28:
                    continue
                for k in range(a + 1):
                    if (a == 0) != (k == 0):
                        continue
                    j = k if k < 2 else 1 + (k + 1)//2
                    if 3*ell + j > 28:
                        continue
                    C = min(3*k, (a + k)//2)
                    for i in range(6):
                        U = 348 + 4*b + (3 + i)*ell + 2*s + C
                        upper[i] = max(upper[i], U)
assert upper == [423, 430, 438, 446, 454, 462]
~~~

## Remaining checks, in dependency order

1. **Equality.** P → §21 corollary → §22 (1) and no graph reduction. B and W → §23 (2)–(6) → §24 support bound and (8) → §25 L890–901 excludes 15. Then G1 and D give L919–921. At 13 points the margin is only two in the comparison for $4|G|$. [verify.py L330–390](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/verify.py#L330-L390) takes G1 and D as inputs.
2. **Strict case.** Classification and P → §26 extra unit → §27 $13\le n\le17$ and the excess caps $40,31,22,13,4$. §22 lifting and §26 → §28 tree bound. §§28–30 → §31 via G2. In §29 the graph through $u$ of the residue is precisely the induced graph after removing $x,y$ and the ends of the matched edges, ignoring isolates. A further reduction would concatenate with the first. The post-deletion inequality above holds for every maximum packing of the residue. These are the two local hypotheses to check when reading Twenty-three L314–324. No claim that all its other point graphs have the same properties is needed. The ordinary whole-family bound N9 still enters that upstream test.
3. **Two independent price inputs.** §§32–33 and the designs yield $\sum_U F_D(U)\le Dm$ by fresh permutations. The first $i$ rounds avoid the original neighbourhood and the next selects the row. The six edge weights occur twice per row, giving §34 L1234. Separately §§28,31–34,37 justify the degree-list pruning and pair **lower** prices in §§35–36. The [graph-floor array](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/verify.py#L390-L409) assumes G2. The [shadow recursion and charging](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/verify.py#L699-L803) use G3 together with the §39 split. In §40 take the larger endpoint price for the same pair graph and minimize subject to the excess cap and even degree sum. A check starting from the printed price tables tests only this downstream comparison.
4. **Conclusion.** §41 L1502–1520 contradicts the §34 upper price. L1522–1528 lifts by rank and family size at price $(k-2)p+p+(k-1)(\nu-p)$. L1530–1547 uses the first active point so the ordered-prefix condition descends. The edge cover implies $|E|-r\nu\le\operatorname{ex}_r(n,K)$. Packing the simplices and using all residual single edges realizes exactly that cost. The Aharoni–Zerbib citation gives context and the Davis citation credits the lifting method.

**Scope.** This is a dependency analysis. It leaves P's unread cases, the written W and G arguments, T10 and N9, the enumeration coverage and its translation to the numerical inputs for separate review. The [xc4676 review](https://erdosproblemaday.com/submission/xc4676) lists twelve finite hypotheses for the full Lean reduction. Removing the global inequality here does not discharge the graph and cut inputs. No new rerun of an upstream batch or Lean verification is claimed.
