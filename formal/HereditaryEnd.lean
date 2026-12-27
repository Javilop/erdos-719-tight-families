import HereditaryPairs

/-!
Interface to the small-link tables and packing designs.
The first theorem below proves the support reduction, feeding only
the local data into the external small-link implication.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

def Expensive (T : Family) : Prop :=
  ∀ Q ⊆ T, Packing 2 Q → Q.card = nu 2 T → ¬ Cost 2 (T \ Q) (2*Q.card)

/-- The graph and cut inputs are isolated here. The two lower bounds
use the size of the ambient active point set. At order 14 a link on
fewer than thirteen points also satisfies the weaker bound 73. -/
def SmallLinks : Prop :=
  ∀ F : Family, Uniform 4 F → 12 ≤ (points F).card → (points F).card ≤ 14 →
    ((points F).card = 14 → excess F ≤ 13) →
    (∀ v ∈ points F, 11 ≤ nu 2 (link F v) ∧ Expensive (link F v) ∧
      NoReduction (link F v)) →
    ∀ v ∈ points F, (if (points F).card = 14 then 73 else 78) ≤ (link F v).card

/-- Only three ordinary packing design inequalities are needed. Their
constants are 4-subset counts 495, 715, 1001 and packing sizes 51, 65, 91. -/
def DesignBounds : Prop :=
  ∀ F : Family, Uniform 4 F →
    ((points F).card = 12 → F.card * 51 ≤ nu 3 F * 495) ∧
    ((points F).card = 13 → F.card * 65 ≤ nu 3 F * 715) ∧
    ((points F).card = 14 → F.card * 91 ≤ nu 3 F * 1001)

variable {F : Family}

lemma support_reduction (TD : ThroughTen) (PB : Profiles) (h : Tight F)
    (hne : F.Nonempty) (hl : LinkTest F) (hm : nu 3 F ≤ 23) :
    12 ≤ (points F).card ∧ (points F).card ≤ 14 ∧
      ((points F).card = 14 → excess F ≤ 10) := by
  obtain ⟨M,hs,hp,he⟩ := attains 3 F
  obtain ⟨B,hB⟩ := PB F h.rows h.sharp M hs hp he
  have hsum := hB.sum_lower TD h.rows hl
  have hr := hB.total.range hm (by omega)
  refine ⟨twelve_points TD hne h.rows hl,?_,?_⟩
  · by_contra hb
    have hn : (points F).card = 15 := by omega
    exact no_fifteen TD PB h hl (hr.2 hn) hn
  · intro hn
    have hb := hB.total
    rw [hn] at hb
    have := hb.fourteen hm
    omega

theorem local_contradiction (TD : ThroughTen) (PB : Profiles)
    (SL : SmallLinks) (D : DesignBounds) (F : Family) (hne : F.Nonempty)
    (h : Tight F) (hm : nu 3 F ≤ 23) (hl : LinkTest F) : False := by
  obtain ⟨hn₁,hn₂,he⟩ := support_reduction TD PB h hne hl hm
  have hh := SL F h.rows hn₁ hn₂ (fun hx => (he hx).trans (by decide)) (by
    intro v hv
    have h11 := eleven TD h.rows hl (link_ne hv)
    refine ⟨h11,fun Q hs hp hq hc => ?_,pair_test h.rows hl⟩
    exact hl v Q hs hp (card_pos.mp (by omega)) (hc.sub outside_sub))
  have hs := sum_floor (B := fun v => (link F v).card) hh
  rw [count_links h.rows] at hs
  obtain ⟨h12,h13,h14⟩ := D F h.rows
  by_cases hn : (points F).card = 14
  · rw [ite_eq_left hn] at hs
    have := h14 hn
    omega
  · rw [ite_eq_right hn] at hs
    by_cases hn' : (points F).card = 13
    · have := h13 hn'
      omega
    · have := h12 (by omega)
      omega

/-- Claim 1 of Reduction 1, without any global four-set inequality as an input. -/
theorem hereditary_twenty_three (P : PointLemma) (TD : ThroughTen) (PB : Profiles)
    (SL : SmallLinks) (D : DesignBounds) : EqualityThrough 23 :=
  hereditary_of_links P (local_contradiction TD PB SL D)

end TightFamilies
