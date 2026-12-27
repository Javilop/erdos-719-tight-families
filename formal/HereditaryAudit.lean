import HereditaryEquality
import HereditaryDesigns

/-! Independent statement checks for the principal deductions. -/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

example (P : PointLemma) (F : Family) (h : Critical F) (U : Row) (hu : U ∈ F) :
    ¬ ∃ C : Family, C.card ≤ 3 ∧ ∀ X ∈ F \ untouched F {U},
      ∃ D ∈ C, D.card = 3 ∧ D ⊆ X :=
  h.no_cheap_row P hu

example (P : PointLemma) (TD : ThroughTen) (PB : Profiles) (SL : SmallLinks)
    (F : Family) (hf : ∀ U ∈ F, U.card = 4)
    (ht : ∀ H ⊆ F, ∃ C : Family, C.card ≤ 3*nu 3 H ∧ Pays 3 C H)
    (he : ∀ C : Family, Pays 3 C F → 3 * nu 3 F ≤ C.card)
    (hm : nu 3 F ≤ 23) :
    ∃ S : Family, S.card = nu 3 F ∧ (∀ W ∈ S, W.card = 5) ∧
      (∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).card < 3) ∧
      F = S.biUnion (fun W => W.powersetCard 4) :=
  hereditary_twenty_three P TD PB SL design_bounds F ⟨hf,ht,he⟩ hm

example (P : PointLemma) (TD : ThroughTen) (PB : Profiles) (SL : SmallLinks) (F : Family)
    (hf : ∀ U ∈ F, U.card = 4) (hm : nu 3 F ≤ 24) :
    ∃ C : Family, C.card ≤ 3 * nu 3 F ∧
      ∀ U ∈ F, ∃ t ∈ C, t.card = 3 ∧ t ⊆ U :=
  through_twenty_four P (hereditary_and_extra P TD PB SL).1 hf hm

example (P : PointLemma) (TD : ThroughTen) (PB : Profiles) (SL : SmallLinks) (F : Family) (h : MinimalFailure F)
    (v : ℕ) (Q : Family) (hs : Q ⊆ link F v)
    (hp : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → (X ∩ Y).card < 2)
    (hn : Q.Nonempty) (hr : nu 3 F - Q.card ≤ 23) :
    ¬ ∃ C : Family, C.card ≤ 2*Q.card+1 ∧
      ∀ U ∈ (link F v \ Q).filter (fun X => ∃ Y ∈ Q, 2 ≤ (X ∩ Y).card),
      ∃ t ∈ C, t.card = 2 ∧ t ⊆ U :=
  extra_unit P (hereditary_and_extra P TD PB SL).1 h hs hp hn hr

example (F : Family) (hf : Uniform 4 F) :
    ((points F).card = 12 → F.card * 51 ≤ nu 3 F * 495) ∧
    ((points F).card = 13 → F.card * 65 ≤ nu 3 F * 715) ∧
    ((points F).card = 14 → F.card * 91 ≤ nu 3 F * 1001) :=
  design_bounds F hf


example (P : PointLemma) (TD : ThroughTen) (PB : Profiles) (SL : SmallLinks)
    (F : Family) (hf : Uniform 4 F) (hn : nu 3 F ≤ 23) :
    (Good F ∧ Sharp F) ↔ ∃ b, Blocks F b :=
  equality_iff P (hereditary_and_extra P TD PB SL).1 hf hn

#print axioms Blocks.good
#print axioms Blocks.sharp
#print axioms deletion_cost
#print axioms deletion
#print axioms Critical.no_cheap_row
#print axioms Critical.alternative
#print axioms Critical.links
#print axioms MinimalFailure.basic
#print axioms pair_test
#print axioms eleven
#print axioms twelve_points
#print axioms Ledger.fourteen
#print axioms Ledger.fifteen
#print axioms Tight.extension
#print axioms no_fifteen
#print axioms support_reduction
#print axioms local_contradiction
#print axioms hereditary_twenty_three
#print axioms extra_unit
#print axioms through_succ
#print axioms through_twenty_four
#print axioms equality_iff
#print axioms Design.averaging
#print axioms Design.data_of_check
#print axioms Design.data12
#print axioms Design.data13
#print axioms Design.data14
#print axioms design_bounds
#print axioms hereditary_and_extra

end TightFamilies
