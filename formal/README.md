# The hereditary step in Lean

This directory checks a **conditional reduction** for the four-set part of
[the paper](../paper.tex). For the mathematical argument, including the
inputs still to be checked by hand, see
[Hereditary equality through 23 and the extra unit](../HEREDITARY-EQUALITY.md).
The global covering inequality through packing number 23 is absent from
the inputs. In particular the proof may be read without assuming it.

[HereditaryAudit.lean](HereditaryAudit.lean) contains six expanded
statement tests. Start with the second, third and fourth. They check
the classification within the hereditary class, the resulting cover bound
through 24, and the extra unit on outside neighbours respectively.
The Lean namespace is `TightFamilies`.

## Objects

In [HereditaryBase.lean](HereditaryBase.lean) a family is a finite set of
finite subsets of the natural numbers. With label size k, two members touch
when at least k points are shared. The function nu k F chooses a packing of
maximum cardinality among actual subfamilies. Cost k F n asserts the existence
of a set of at most n labels covering F. Each label used to meet a row has
exactly k points and is contained in the row.

In rank four, Good is an upper bound of three times the packing number,
Sharp the reverse inequality. Hered requires Good of all subfamilies, including
the family itself. Tight combines uniformity, Hered and Sharp. A
MinimalFailure violates Good and has Good on each proper subfamily.
The critical equality object instead has Tight, fails to be a block system
and has only block systems as smaller tight subfamilies.
[Blocks](HereditaryBlocks.lean) uses actual five-point supports meeting
pairwise in at most two points. The converse, equality on every block system,
is proved without external inputs in
[HereditaryEquality.lean](HereditaryEquality.lean).

## What the proof uses

Each entry is a proposition passed as a theorem argument. None is added
as a Lean axiom. Standard axiom reports therefore do **not** certify these
mathematical premises.

| Parameter | Mathematical obligation outside Lean |
|---|---|
| [PointLemma](HereditaryUnit.lean) | The point-link lemma in [§2](../paper.tex#L79-L91), including the alternatives and the exact sum of packing numbers. |
| [ThroughTen](HereditaryTen.lean) | TD in [§1 of the note](../HEREDITARY-EQUALITY.md). For a triple family of packing number p at most ten, some maximum packing can be removed leaving a cover by 2p pairs. |
| [Profiles](HereditaryProfile.lean) | For each maximum packing of a four-set family with Sharp, the ordinary and clean-book prices and the total [Ledger](HereditaryLedger.lean) of §3 of the note. This includes the witness and simultaneous-choice arguments. |
| [SmallLinks](HereditaryEnd.lean) | The local graph and cut implication SL, including its finite tables. The required per-link floors by ambient order 12, 13, 14 are 78, 78, 73. |

[HereditaryDesigns.lean](HereditaryDesigns.lean) proves DesignBounds and supplies it to the final theorem
`TightFamilies.hereditary_and_extra`. The latter has the four premises listed above.

Here is the correspondence for Profiles.
For the chosen maximum packing take the prices
Bᵥ = 3dᵥ − 2cᵥ + τ(Aᵥ) from §3 of the note. If this packing contains the
lifts of a maximum link packing Q at v, it has no other row through v.
The projections of any additional such rows would extend Q. Every link
triple meets Q in a pair, so Aᵥ is empty. The `clean` field uses only the
consequences Bᵥ ≥ 3|Q| − 2cᵥ and τ(Lᵥ ∖ Q) ≤ 3|Q| − 3cᵥ.
The price sum is bounded by the first displayed inequality under
**Total cost** in §3. The variables b, l, s, a, z, k and C of Ledger
have the names used there, with l standing for the long-book count.
For k ≥ 2, the witness saving gives 6l + k + 2 ≤ 2m. The bound C ≤ 2k from the through-nine
input is unnecessary in this numerical step. That earlier result may
still enter SL.

## Which steps are checked

1. [Links](HereditaryLinks.lean) and [Deletion](HereditaryDeletion.lean)
   prove packing extension, prices and the equality forced on the untouched
   family. Offset zero is used for equality and offset one for strict failure.
2. [Pivot](HereditaryPivot.lean) proves the label multiplicity step by
   changing the centre of a singleton after fixing the deletion. It derives
   the full test on nonempty link packings. [Pairs](HereditaryPairs.lean)
   then proves the no-reduction test on each pair graph.
3. [Points](HereditaryPoints.lean) proves the cut cover and the total link
   incidence count. [Profile](HereditaryProfile.lean) uses heredity on the
   actual order-fifteen remainder to extend eleven lifts. The new maximum
   packing may have entirely different prices. The resulting total is at
   least 349 against a proved upper bound of 348. At order fourteen,
   [Ledger](HereditaryLedger.lean) gives 342, so the excess is at most 10.
4. [End](HereditaryEnd.lean) proves hereditary equality through 23 from
   the four parameters and DesignBounds. In [Unit](HereditaryUnit.lean), this
   classification and PointLemma alone imply the extra unit and the
   covering inequality through 24. A singleton needs at most three pairs.
   The extra unit would demand four. Strong induction on the family
   rules out all failures through 24.
5. The [design checker](HereditaryCheck.lean) verifies all row sizes and
   intersections in the constructions on [12](HereditaryPacking12.lean),
   [13](HereditaryPacking13.lean) and [14](HereditaryPacking14.lean)
   points by kernel reduction. The counts are 51, 65 and 91. The
   [averaging lemma](HereditaryMean.lean) gives each design inequality
   for every uniform family of the given order, by counting over permutations.
   These three bounds require no mathematical parameters.

## Reproduction

Use Lean 4.36.0, the included Mathlib manifest and Python 3.10 or later.
From this directory run

~~~sh
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' Hereditary*.lean | sort -u)
lake env python3 -Bu replay.py
~~~

The script rebuilds twenty modules in a fresh directory, checks 29
axiom reports, rejects seven altered statements, and runs `leanchecker --fresh` on HereditaryAudit with
all imports. Only propext, Classical.choice and Quot.sound are allowed
in the checked reports. The source and cache environment are separate
from the older finite computations of this repository.
