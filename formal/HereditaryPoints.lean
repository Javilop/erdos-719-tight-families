import HereditaryLedger

/-!
Supports, balanced cuts and counting point links.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

def points (F : Family) : Row := F.biUnion id

variable {F T : Family} {q A B : Row} {v : ℕ}

lemma mem_points : v ∈ points F ↔ ∃ U ∈ F, v ∈ U := by simp [points]

lemma link_ne (hv : v ∈ points F) : (link F v).Nonempty := by
  obtain ⟨U,hu,h⟩ := mem_points.mp hv
  exact ⟨_,mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,h⟩,rfl⟩⟩

lemma link_ground (hq : q ∈ link F v) : q ⊆ (points F).erase v := by
  obtain ⟨hu,hv⟩ := link_mem.mp hq
  intro t ht
  exact mem_erase.mpr ⟨fun he => hu (he ▸ ht),mem_points.mpr ⟨_,hv,mem_insert_of_mem ht⟩⟩

lemma split_small {k : ℕ} (ha : A.card ≤ 5+k) :
    ∃ B C : Row, A = B ∪ C ∧ B.card ≤ 5 ∧ C.card ≤ k := by
  obtain ⟨B,hb,hc⟩ := subrow (min_le_right 5 A.card)
  refine ⟨B,A \ B,?_,by omega,by rw [card_sdiff_of_subset hb]; omega⟩
  ext x
  simp only [mem_union,mem_sdiff]
  by_cases hx : x ∈ B
  · exact ⟨fun _ => Or.inl hx,fun _ => hb hx⟩
  · simp [hx]

lemma cut_price {k : ℕ} (ha : A.card ≤ 5+k) (ht : Uniform 3 T) (hg : ∀ t ∈ T, t ⊆ A) :
    Cost 2 T (10+k.choose 2) := by
  obtain ⟨B,C,rfl,hb,hc⟩ := split_small ha
  have pairBound (W : Row) {n : ℕ} (hw : W.card ≤ n) : (W.powersetCard 2).card ≤ n.choose 2 := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 hw
  refine ⟨B.powersetCard 2 ∪ C.powersetCard 2,
    (card_union_le _ _).trans (Nat.add_le_add (pairBound B hb) (pairBound C hc)),
    fun U hu => ?_⟩
  have hsub : U ⊆ (U ∩ B) ∪ (U ∩ C) := by
    intro x hx
    rcases mem_union.mp (hg _ hu hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have he := (card_le_card hsub).trans (card_union_le _ _)
  rw [ht _ hu] at he
  by_cases h : 2 ≤ (U ∩ B).card
  · obtain ⟨t,hs,hc'⟩ := subrow h
    exact ⟨t,mem_union_left _ (mem_powersetCard.mpr ⟨hs.trans inter_subset_right,hc'⟩),
      hc',hs.trans inter_subset_left⟩
  · obtain ⟨t,hs,hc'⟩ := subrow (show 2 ≤ (U ∩ C).card by omega)
    exact ⟨t,mem_union_right _ (mem_powersetCard.mpr ⟨hs.trans inter_subset_right,hc'⟩),
      hc',hs.trans inter_subset_left⟩

lemma link_card (F : Family) (v : ℕ) :
    (link F v).card = (F.filter (v ∈ ·)).card := by
  apply card_image_of_injOn
  intro X hx Y hy he
  have hv := (mem_filter.mp hx).2
  have hw := (mem_filter.mp hy).2
  exact (insert_erase hv).symm.trans ((congrArg (insert v) he).trans (insert_erase hw))

theorem count_links (hf : Uniform 4 F) :
    ∑ v ∈ points F, (link F v).card = F.card * 4 := by
  simp_rw [link_card, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro U hu
  rw [← card_filter]
  have he : (points F).filter (· ∈ U) = U := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_points.mpr ⟨U,hu,h⟩,h⟩⟩
  rw [he,hf U hu]

lemma price_low (hl : LinkTest F) (hv : v ∈ points F) :
    ¬ Cost 2 (link F v) (2*nu 2 (link F v)) := by
  obtain ⟨Q,hs,hp,he⟩ := attains 2 (link F v)
  have hn := card_pos.mp (he.symm ▸ p_pos (link_ne hv) : 0 < Q.card)
  intro hc
  apply hl v Q hs hp hn
  rw [he]
  exact hc.sub (outside_sub.trans sdiff_subset)

theorem twelve_points (TD : ThroughTen) (hn : F.Nonempty) (hf : Uniform 4 F) (hl : LinkTest F) :
    12 ≤ (points F).card := by
  obtain ⟨U,hu⟩ := hn
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by rw [hf _ hu]; decide)
  have ha := mem_points.mpr ⟨U,hu,hv⟩
  have hp := eleven TD hf hl (link_ne ha)
  by_contra ht
  apply price_low hl ha
  apply (cut_price (k := 5) (A := (points F).erase v) _ (link_uniform hf)
    (fun _ h => link_ground h)).mono
  · change 20 ≤ _
    omega
  · rw [card_erase_of_mem ha]
    omega

end TightFamilies
