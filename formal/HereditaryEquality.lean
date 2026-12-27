import HereditaryEnd

/-!
The converse for equality is unconditional. The labels used in distinct
blocks are disjoint groups, even if the supports have two common points.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

variable {F S C : Family} {b : ℕ}

def internal (C : Family) (W : Row) : Family :=
  C.filter fun D => D.card = 3 ∧ D ⊆ W

lemma block_price (hs : Uniform 5 S) (hc : Pays 3 C (expansion S)) (W : Row)
    (hw : W ∈ S) : 3 ≤ (internal C W).card := by
  have he := hs W hw
  have hsub : W ⊆ (internal C W).biUnion (fun D => W \ D) := by
    intro x hx
    have hu : W.erase x ∈ expansion S := expansion_mem.mpr
      ⟨W,hw,erase_subset _ _,by rw [card_erase_of_mem hx,he]⟩
    obtain ⟨D,hd,h3,hd'⟩ := hc _ hu
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,h3,hd'.trans (erase_subset _ _)⟩,
      mem_sdiff.mpr ⟨hx,fun h => notMem_erase _ _ (hd' h)⟩⟩
  have hsum : ∑ D ∈ internal C W, (W \ D).card = (internal C W).card * 2 := by
    apply sum_const_nat
    intro D hd
    obtain ⟨_,h3,hw'⟩ := mem_filter.mp hd
    rw [card_sdiff_of_subset hw',he,h3]
  have hle := (card_le_card hsub).trans card_biUnion_le
  rw [hsum] at hle
  omega

theorem Blocks.sharp (h : Blocks F b) : Sharp F := by
  intro C hc
  obtain ⟨S,hn,hs,hp,hF⟩ := h.counted
  have hdis : (↑S : Set Row).PairwiseDisjoint (internal C) := by
    apply pairwiseDisjoint_iff.mpr
    intro W hw X hx he
    obtain ⟨D,hd⟩ := he
    obtain ⟨hw',hx'⟩ := mem_inter.mp hd
    obtain ⟨_,h3,hw''⟩ := mem_filter.mp hw'
    obtain ⟨_,_,hx''⟩ := mem_filter.mp hx'
    have hle := card_le_card (subset_inter hw'' hx'')
    by_contra hne
    have hh := hp W hw X hx hne
    omega
  have hsub : S.biUnion (internal C) ⊆ C := by
    intro D hd
    obtain ⟨W,_,hw⟩ := mem_biUnion.mp hd
    exact (mem_filter.mp hw).1
  have hle := card_le_card hsub
  rw [card_biUnion hdis] at hle
  rw [← hn,Nat.mul_comm]
  have hh : (∑ _ ∈ S, (3 : ℕ)) = S.card * 3 := sum_const_nat (fun _ _ => rfl)
  rw [← hh]
  exact (sum_le_sum (block_price hs (hF ▸ hc : Pays 3 C (expansion S)))).trans hle

theorem equality_iff (P : PointLemma) (E : EqualityThrough 23) (hf : Uniform 4 F)
    (hn : nu 3 F ≤ 23) : (Good F ∧ Sharp F) ↔ ∃ b, Blocks F b := by
  constructor
  · exact fun h => ⟨_,equality_all P E hf hn h.2⟩
  · rintro ⟨_,hb⟩
    exact ⟨hb.good,hb.sharp⟩

end TightFamilies
