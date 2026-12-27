import HereditaryLinks
import HereditaryBlocks

/-!
The deletion estimate is proved simultaneously for tight families
(offset = 0) and strict minimal counterexamples (offset = 1).
No assumption about all families of a given packing number enters here.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

variable {F P Q H : Family} {q : Row} {v c s : ℕ}

lemma stays : untouched F P ⊆ F := fun _ h => (remains.mp h).1

lemma proper_remainder (hF : Uniform 4 F) (hp : P ⊆ F) (hn : P.Nonempty) :
    untouched F P ⊂ F := by
  obtain ⟨X,hx⟩ := hn
  refine (ssubset_iff_of_subset stays).mpr ⟨X,hp hx,fun hm => ?_⟩
  have he := (remains.mp hm).2 X hx
  rw [inter_self,hF X (hp hx)] at he
  omega

lemma extend_packing (hF : Uniform 4 F) (hp : P ⊆ F) (hpack : Packing 3 P) :
    P.card + nu 3 (untouched F P) ≤ nu 3 F := by
  obtain ⟨R,hr,hrp,hcard⟩ := attains 3 (untouched F P)
  obtain ⟨hu,he⟩ := Packing.union_card hpack hrp (hF.down hp) (by
    intro X hx Y hy
    rw [inter_comm]
    exact (remains.mp (hr hy)).2 _ hx)
  rw [← hcard, ← he]
  exact le_nu (union_subset hp (hr.trans stays)) hu

lemma combine (h1 : Cost 3 (F \ H) c) (h2 : Cost 3 H s) : Cost 3 F (c+s) := by
  apply (h1.union h2).sub
  intro U hu
  by_cases hh : U ∈ H
  · exact mem_union_right _ hh
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hh⟩)

def Lower (F : Family) (offset : ℕ) : Prop :=
  ∀ C : Family, Pays 3 C F → 3 * nu 3 F + offset ≤ C.card

structure Tight (F : Family) : Prop where
  rows : Uniform 4 F
  hered : Hered F
  sharp : Sharp F

lemma MinimalFailure.lower (h : MinimalFailure F) : Lower F 1 := by
  intro C hc
  by_contra ht
  exact h.bad ⟨C,by omega,hc⟩

lemma MinimalFailure.hered (h : MinimalFailure F) (hs : H ⊂ F) : Hered H := by
  intro T ht
  exact h.proper T ⟨ht.trans hs.1,fun hf => hs.2 (hf.trans ht)⟩

lemma Lower.remainder {d : ℕ} (h : Lower F d) (hc : Cost 3 (F \ H) c)
    (ht : Cost 3 H s) : 3 * nu 3 F + d ≤ c+s := by
  obtain ⟨C,hC,hp⟩ := combine hc ht
  exact (h C hp).trans hC

theorem deletion {d : ℕ} (hF : Uniform 4 F) (h : Lower F d)
    (hp : P ⊆ F) (hpack : Packing 3 P) (hh : Hered (untouched F P))
    (hc : Cost 3 (F \ untouched F P) (3*P.card+d)) :
    nu 3 F = P.card + nu 3 (untouched F P) ∧ Tight (untouched F P) := by
  have he := extend_packing hF hp hpack
  have hl := h.remainder hc (hh _ (Finset.Subset.refl _))
  refine ⟨by omega,hF.down stays,hh,fun C hC => ?_⟩
  have hb := h.remainder hc (show Cost 3 _ C.card from ⟨C,le_rfl,hC⟩)
  omega

theorem MinimalFailure.no_discount (h : MinimalFailure F)
    (hp : P ⊆ F) (hpack : Packing 3 P) (hn : P.Nonempty) :
    ¬ Cost 3 (F \ untouched F P) (3*P.card) := by
  intro hc
  have hrem := h.proper _ (proper_remainder h.rows hp hn)
  have he := extend_packing h.rows hp hpack
  have hl := h.lower.remainder hc hrem
  omega

lemma lift_nonempty (v : ℕ) (hn : Q.Nonempty) : (liftAt v Q).Nonempty :=
  hn.image _

theorem MinimalFailure.alternative (h : MinimalFailure F) (hl : q ∈ link F v) :
    Alternative F v q := by
  by_contra hn
  have hq : ({q} : Family) ⊆ link F v := singleton_subset_iff.mpr hl
  have hh := h.no_discount (lift_sub hq) (lift_packing Packing.singleton)
    (lift_nonempty v (singleton_nonempty q))
  rw [lift_card hq,card_singleton,Nat.mul_one] at hh
  exact hh (cheap_single h.rows hl hn)

/-- The basic price test in any minimal failure, without any further hypothesis. -/
theorem MinimalFailure.basic (h : MinimalFailure F) (hs : Q ⊆ link F v)
    (hp : Packing 2 Q) (hn : Q.Nonempty) :
    ¬ Cost 2 (outside (link F v) Q) (2*Q.card) := by
  intro hc
  apply h.no_discount (lift_sub hs) (lift_packing hp) (lift_nonempty v hn)
  rw [lift_card hs, show 3*Q.card = Q.card+2*Q.card by omega]
  exact deletion_cost h.rows hs hc

end TightFamilies
