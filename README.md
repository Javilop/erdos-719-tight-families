# Tight families of four-sets and the bound through twenty-nine

**Javi Lopez · 19 December 2026** · [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](https://github.com/Javilop/erdos-719-tight-families/actions/workflows/verify.yml) · [Erdős #719](https://www.erdosproblems.com/719)

**29 December 2026.** The [EPAD review](https://erdosproblemaday.com/submission/4zz7qr) suggested making two steps explicit. [Section 14](paper.tex#L530-L534) explains why each crossing is charged to just one block. [Section 19](paper.tex#L694-L701) explains why reciprocity here forces a mutual pair. The statements, pagination and computational inputs are unchanged.

Two four-sets touch when they have three common elements. A packing is a choice of four-sets, no two touching. A cover is a list of triples with at least one triple in every four-set.

- If the maximum packing has size at most **23**, a minimum cover has size exactly three times the packing number if and only if the family is a union of complete blocks. A block consists of the five four-sets on a five-element support. Distinct block supports have at most two common elements.
- For sets of size **k ≥ 4**, with faces of size **k − 1**, the cover number is at most **(k − 1)ν** whenever the packing number **ν ≤ 29**. The ground set can be arbitrarily large.

The point-link lemma in Section 2 has no numerical restriction on the packing number. It treats a packing through a single point for which removal of the packing and its neighbours leaves a system of blocks. Sections 3–20 prove the lemma, Sections 21–25 classify equality and Sections 26–41 establish the covering inequality.

### Application to Erdős–Sauer

For rank three, the decomposition bound follows if each component of the tetrahedra, joined along common triples, has packing number at most 29. Section 41 gives the corresponding sufficient condition at every rank r ≥ 3. It first groups the simplices by their first r − 3 points in a fixed order. This is a partial result on [Problem 719](https://www.erdosproblems.com/719).

### Hereditary reduction

[The standalone note](HEREDITARY-EQUALITY.md) explains how to replace the two appeals to the global through-23 result by a hereditary equality argument. [The Lean development](formal/README.md) checks the deductions from explicit local hypotheses, including the extra unit, the three packing designs and the averaging inequalities. The mathematical inputs still requiring separate verification are listed there. The paper is unchanged.

[Packing prices for an arbitrary maximum packing](PACKING-PRICES.md) proves the three estimates in input B. The [Lean check](BChoice.lean) covers simultaneous choice on the replacement codes. The [finite check](b_check.py) starts from four-element sets and uses their intersections directly. The translation to codes and the covering arguments are given in the note.

[Alternative final comparison](DUAL-4zz7qr.md) replaces the degree-list search, imported twelve-point cut table G3 and final dynamic program on the strict side. Run `python3 -IBS dual_check.py` for all five orders with [integer data](dual-data.txt). This supplementary certificate is conditional on the written inputs listed there. It does not change the Lean theorems.

### The strict case through 29

[Standalone proof for §§27–41](STRICT-4zz7qr.md) from the stated link and graph inputs. Run `python3 -IBS strict_replay.py` for an independent implementation of the arithmetic, including all three designs, the support bounds and the integer comparison for orders 13–17. The second program reads the same `dual-data.txt` and needs no search package. The public arithmetic artifact includes `strict.txt`.

### Verification

The mathematical argument is written in the paper. These programs check its finite steps, examples and sensitivity to selected alterations. These finite checks are separate from the conditional Lean development. In particular, bounded checks on the exterior points illustrate the unrestricted proof. The earlier theorems used as inputs are listed in the [source notes](THIRD-PARTY-NOTICES.md).

Use Python 3.10 or later with its standard library and a C++20 compiler supporting signed 128-bit integers. Run from the repository root.

```sh
python3 -EB -O verify.py
python3 -EB -O verify.py --negative
c++ -std=c++20 -O3 -Wall -Wextra weights.cpp -o weights
./weights
./weights --negative
```

[verify.py](verify.py) checks the choices at up to three owners, the local arrow tests, all 1,024 graphs in the block count, the support bounds, the order-twenty design, degree prices, cuts and the final comparisons. The negative suite must reject all 18 changes at their expected checks.

[weights.cpp](weights.cpp) recomputes the tables of Sections 35–36 from the earlier graph bounds by direct enumeration of degree lists. It implements the integer arithmetic separately and omits the prefix price shortcut. Its negative control raises a single table entry and must fail at that entry. Compile with assertions enabled.

See the [expected output](counts.txt) and [file digests](SHA256SUMS). To check the files, run `sha256sum --check SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. To build the article, run `tectonic paper.tex` with TeX Gyre Pagella available.

A separate [verification guide](VERIFICATION-GUIDE-4zz7qr.md) follows Sections 2–41 and the cited inputs. Its companion [tight-independent.py](tight-independent.py) recomputes the block budget, the support caps, the shadow recursion and an integer form of the final comparison: run `python3 tight-independent.py paper.tex`.

The separate [Lean 4.36 proof](https://github.com/Javilop/erdos-719-five-points/tree/1feddd4c59fa54e1ac4c2e87a89a337fee2135f3/formal-links) verifies the link lifting, graph expansion and deletion inequality used in Sections 22 and 28. The paper gives the derivation of the no-reduction hypothesis in Section 21 and the elementary component counts. For the critical family used in reduction 1, [HereditaryPivot](formal/HereditaryPivot.lean) and [HereditaryPairs](formal/HereditaryPairs.lean) also derive the no-reduction property in Lean under the point-link hypothesis P.

### Authorship and licensing

Javi Lopez directed the work and used OpenAI Codex extensively in research, proof development, coding, testing and writing. The code is under the [MIT license](LICENSE). The article, source text and data are under [CC BY 4.0](LICENSE-DATA). See [citation metadata](CITATION.cff).
