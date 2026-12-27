import HereditaryDeletion

/-!
The extra unit and the singleton argument. Both external inputs are
explicit propositions, left as parameters and never postulated as axioms.
The cutoff s is arbitrary. The application takes s = 23.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

/-- Input P, the point-link lemma of Section 2. -/
def PointLemma : Prop :=
  ∀ (F : Family) (v : ℕ) (Q : Family) (b : ℕ),
    Uniform 4 F → Q ⊆ link F v → Packing 2 Q → Q.Nonempty →
    Blocks (untouched F (liftAt v Q)) b →
    nu 3 F = Q.card + b →
    (∀ q ∈ Q, Alternative F v q) →
    (∃ r, Blocks F r) ∨ ∃ C : Family, Pays 3 C F ∧ C.card < 3 * nu 3 F

/-- Input E(s). Only families already known to be hereditarily tight
are classified. In particular E(s) asserts no upper bound for a family
with a strict violation. -/
def EqualityThrough (s : ℕ) : Prop :=
  ∀ H : Family, Tight H → nu 3 H ≤ s → Blocks H (nu 3 H)

variable {F Q : Family} {q : Row} {s v : ℕ}

/-- A price of 2j+1 would make the actual remainder a tight family.
The packing number on that remainder is exactly m-j. -/
lemma MinimalFailure.tight_remainder (h : MinimalFailure F)
    (hs : Q ⊆ link F v) (hp : Packing 2 Q) (hn : Q.Nonempty)
    (hc : Cost 2 (outside (link F v) Q) (2*Q.card+1)) :
    nu 3 F = Q.card + nu 3 (untouched F (liftAt v Q)) ∧
    Tight (untouched F (liftAt v Q)) := by
  have hh := h.hered (proper_remainder h.rows (lift_sub hs) (lift_nonempty v hn))
  have hd := deletion h.rows h.lower (lift_sub hs) (lift_packing hp) hh (by
    rw [lift_card hs, show 3*Q.card+1 = Q.card+(2*Q.card+1) by omega]
    exact deletion_cost h.rows hs hc)
  rwa [lift_card hs] at hd

/-- Claim 2, the extra unit. No cutoff on the original F. -/
theorem extra_unit (P : PointLemma) (E : EqualityThrough s)
    (h : MinimalFailure F) (hs : Q ⊆ link F v) (hp : Packing 2 Q)
    (hn : Q.Nonempty) (hr : nu 3 F - Q.card ≤ s) :
    ¬ Cost 2 (outside (link F v) Q) (2*Q.card+1) := by
  intro hc
  obtain ⟨hm,hH⟩ := h.tight_remainder hs hp hn hc
  have hB := E _ hH (by omega)
  rcases P F v Q _ h.rows hs hp hn hB hm (fun _ hq => h.alternative (hs hq))
    with ⟨_,hb⟩ | ⟨C,hC,hc'⟩
  · exact h.bad hb.good
  · have := h.lower C hC
    omega

theorem large_failure (P : PointLemma) (E : EqualityThrough s)
    (h : MinimalFailure F) : s+2 ≤ nu 3 F := by
  obtain ⟨U,hu⟩ := h.nonempty
  have he : U.Nonempty := card_pos.mp (by rw [h.rows _ hu]; decide)
  obtain ⟨v,hv⟩ := he
  have hl : U.erase v ∈ link F v := mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,hv⟩,rfl⟩
  have hs : ({U.erase v} : Family) ⊆ link F v := singleton_subset_iff.mpr hl
  by_contra hn
  have hh := extra_unit P E h hs Packing.singleton (singleton_nonempty _)
    (by rw [card_singleton]; omega)
  rw [card_singleton] at hh
  exact hh (singleton_cost _ (link_uniform h.rows _ hl))

/-- Claim 3, for an arbitrary cutoff. Strong induction is on the family,
not on the conjectured packing bound. -/
theorem through_succ (P : PointLemma) (E : EqualityThrough s)
    (hf : Uniform 4 F) (hn : nu 3 F ≤ s + 1) : Good F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_contra hb
    have hm : MinimalFailure F := ⟨hf,hb,fun G hg =>
      ih G hg (hf.down hg.1) ((nu_mono hg.1).trans hn)⟩
    have := large_failure P E hm
    omega

theorem equality_all (P : PointLemma) (E : EqualityThrough s)
    (hf : Uniform 4 F) (hn : nu 3 F ≤ s) (h : Sharp F) : Blocks F (nu 3 F) := by
  have hh : Hered F := fun _ hg =>
    through_succ P E (hf.down hg) ((nu_mono hg).trans (hn.trans (Nat.le_succ s)))
  exact E F ⟨hf,hh,h⟩ hn

theorem through_twenty_four (P : PointLemma) (E : EqualityThrough 23)
    (hf : Uniform 4 F) (hn : nu 3 F ≤ 24) :
    ∃ C : Family, C.card ≤ 3 * nu 3 F ∧
      ∀ U ∈ F, ∃ t ∈ C, t.card = 3 ∧ t ⊆ U :=
  through_succ P E hf hn

end TightFamilies
