import HereditaryUnit

/-!
A short argument for multiplicity in Section 21.
For a singleton packing, its deleted family is independent of which
vertex of the row is designated as the centre. We can pay with one
choice of centre and invoke the point-link lemma with another.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

variable {F Q : Family} {q U V : Row} {b v : ℕ}

lemma Blocks.counted (h : Blocks F b) : Blocks F (nu 3 F) := by
  obtain ⟨S,_,hs,hp,rfl⟩ := h
  refine ⟨S,le_antisymm (size_le hs hp) ?_,hs,hp,rfl⟩
  obtain ⟨M,hM,hm,hc⟩ := attains 3 (expansion S)
  have he : ∀ X ∈ M, ∃ W ∈ S, X ⊆ W ∧ X.card = 4 :=
    fun X hx => expansion_mem.mp (hM hx)
  choose! f hf hrow using he
  have hinj : Set.InjOn f (↑M : Set Row) := by
    intro X hx Y hy hxy
    by_contra hn
    have hu : X ∈ (f X).powersetCard 4 := mem_powersetCard.mpr (hrow X hx)
    have hv : Y ∈ (f Y).powersetCard 4 := mem_powersetCard.mpr (hrow Y hy)
    rw [hxy] at hu
    exact (hm X hx Y hy hn).not_ge (within (hs _ (hf Y hy)) hu hv)
  have hsub : M.image f ⊆ S := image_subset_iff.mpr hf
  rw [← hc,← card_image_of_injOn hinj]
  exact card_le_card hsub

structure Critical (F : Family) : Prop extends Tight F where
  notBlocks : ¬ Blocks F (nu 3 F)
  smaller : ∀ H ⊂ F, Tight H → Blocks H (nu 3 H)

lemma Critical.lower (h : Critical F) : Lower F 0 := h.sharp

/-- All cheap deletions force a block system on the remainder. -/
lemma Critical.after (h : Critical F) (hs : Q ⊆ F) (hp : Packing 3 Q) (hn : Q.Nonempty)
    (hc : Cost 3 (F \ untouched F Q) (3*Q.card)) :
    nu 3 F = Q.card + nu 3 (untouched F Q) ∧
    Blocks (untouched F Q) (nu 3 (untouched F Q)) := by
  obtain ⟨he,hH⟩ := deletion h.rows h.lower hs hp
    (fun _ hg => h.hered _ (hg.trans stays)) hc
  exact ⟨he,h.smaller _ (proper_remainder h.rows hs hn) hH⟩

lemma Critical.reject (P : PointLemma) (h : Critical F)
    (hs : Q ⊆ link F v) (hp : Packing 2 Q) (hn : Q.Nonempty)
    (hc : Cost 3 (F \ untouched F (liftAt v Q)) (3*Q.card))
    (ha : ∀ q ∈ Q, Alternative F v q) : False := by
  obtain ⟨he,hB⟩ := h.after (lift_sub hs) (lift_packing hp)
    (lift_nonempty v hn) (by rwa [lift_card hs])
  rw [lift_card hs] at he
  rcases P F v Q _ h.rows hs hp hn hB he ha with ⟨_,hb⟩ | ⟨C,hC,hc'⟩
  · exact h.notBlocks hb.counted
  · exact hc'.not_ge (h.sharp C hC)

/-- A tight family has no isolated row. In fact the deletion at each
row needs at least three labels. -/
lemma Tight.neighbour (h : Tight F) (hu : U ∈ F) :
    ∃ V ∈ F, V ≠ U ∧ 3 ≤ (U ∩ V).card := by
  by_contra hn
  obtain ⟨t,ht,h3⟩ := subrow (show 3 ≤ U.card by rw [h.rows _ hu]; decide)
  have hc : Cost 3 (F \ untouched F {U}) 1 := by
    refine ⟨{t},le_of_eq (card_singleton _),fun V hv => ?_⟩
    obtain ⟨hf,hr⟩ := mem_sdiff.mp hv
    have he : V = U := by
      by_contra hne
      refine hr (remains.mpr ⟨hf,fun X hx => ?_⟩)
      rw [mem_singleton.mp hx,inter_comm]
      exact lt_of_not_ge (fun hh => hn ⟨V,hf,hne,hh⟩)
    exact ⟨t,mem_singleton_self _,h3,he.symm ▸ ht⟩
  have hl := Lower.remainder (d := 0) h.sharp hc (h.hered _ stays)
  have hx := extend_packing h.rows (singleton_subset_iff.mpr hu) Packing.singleton
  rw [card_singleton] at hx
  omega

/-- Pivot the singleton to a centre omitted by a neighbour. The original
cover need not have been constructed with this centre. -/
theorem Critical.no_cheap_row (P : PointLemma) (h : Critical F) (hu : U ∈ F) :
    ¬ Cost 3 (F \ untouched F {U}) 3 := by
  intro hc
  obtain ⟨V,hv,hne,h3⟩ := h.toTight.neighbour hu
  have hn : ¬ U ⊆ V := fun hs => hne (eq_of_subset_of_card_le hs
    (by rw [h.rows _ hu,h.rows _ hv])).symm
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  have hl : U.erase z ∈ link F z :=
    mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,hz⟩,rfl⟩
  have he : liftAt z {U.erase z} = {U} := by
    rw [liftAt,image_singleton,insert_erase hz]
  apply h.reject P (singleton_subset_iff.mpr hl) Packing.singleton (singleton_nonempty _)
  · rwa [he,card_singleton,Nat.mul_one]
  · intro q hq
    rw [mem_singleton.mp hq]
    apply alternative_of_no_center h.rows hv hz' _ (link_uniform h.rows _ hl)
    rwa [insert_erase hz,inter_comm]

/-- Every label on every row occurs on another row. -/
theorem Critical.alternative (P : PointLemma) (h : Critical F) (hl : q ∈ link F v) :
    Alternative F v q := by
  by_contra hn
  have hc := cheap_single h.rows hl hn
  rw [liftAt,image_singleton] at hc
  exact h.no_cheap_row P (link_mem.mp hl).2 hc

/-- No cheap outside-neighbour cover at any nonempty link packing. -/
def LinkTest (F : Family) : Prop :=
  ∀ (v : ℕ) (Q : Family), Q ⊆ link F v → Packing 2 Q → Q.Nonempty →
    ¬ Cost 2 (outside (link F v) Q) (2*Q.card)

theorem Critical.links (P : PointLemma) (h : Critical F) : LinkTest F := by
  intro v Q hs hp hn hc
  apply h.reject P hs hp hn
  · rw [show 3*Q.card = Q.card+2*Q.card by omega]
    exact deletion_cost h.rows hs hc
  · exact fun _ hq => h.alternative P (hs hq)

lemma Critical.nonempty (h : Critical F) : F.Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  have hb : Blocks F 0 := by
    refine ⟨∅,rfl,by simp [Uniform],by simp [Packing],?_⟩
    simp [he,expansion]
  exact h.notBlocks hb.counted

/-- If the local link and counting argument rules out tight families
passing the link test, the hereditary equality classification follows. -/
theorem hereditary_of_links {s : ℕ} (P : PointLemma)
    (localBound : ∀ F, F.Nonempty → Tight F → nu 3 F ≤ s → LinkTest F → False) :
    EqualityThrough s := by
  intro F hf hn
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_contra hb
    have hc : Critical F := ⟨hf,hb,fun H hs ht => ih H hs ht ((nu_mono hs.1).trans hn)⟩
    exact localBound F hc.nonempty hf hn (hc.links P)

end TightFamilies
