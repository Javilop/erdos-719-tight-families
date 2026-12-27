import HereditaryBase

/-!
A block has all five four-subsets of its support as rows. The block
alternative of the point-link lemma really excludes a strict violation.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

def expansion (S : Family) : Family := S.biUnion (fun W => W.powersetCard 4)

def Blocks (F : Family) (b : ℕ) : Prop :=
  ∃ S : Family, S.card = b ∧ Uniform 5 S ∧ Packing 3 S ∧ F = expansion S

variable {F S : Family} {b : ℕ}

lemma expansion_mem {X : Row} :
    X ∈ expansion S ↔ ∃ W ∈ S, X ⊆ W ∧ X.card = 4 := by
  simp [expansion]

/-- Pair the rows of a touching family and buy one common label per pair. -/
lemma touching_cost (h : ∀ X ∈ F, ∀ Y ∈ F, 3 ≤ (X ∩ Y).card)
    (n : ℕ) (hn : F.card ≤ 2*n) : Cost 3 F n := by
  induction n generalizing F with
  | zero =>
    have : F = ∅ := card_eq_zero.mp (by omega)
    rw [this]
    exact Cost.empty _ _
  | succ n ih =>
    by_cases hem : F.Nonempty
    · obtain ⟨X,hx⟩ := hem
      by_cases hmore : (F.erase X).Nonempty
      · obtain ⟨Y,hy⟩ := hmore
        obtain ⟨_,hy'⟩ := mem_erase.mp hy
        obtain ⟨L,hL,hc⟩ := subrow (h X hx Y hy')
        have hsub : (F.erase X).erase Y ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
        have hle : ((F.erase X).erase Y).card ≤ 2*n := by
          rw [card_erase_of_mem hy,card_erase_of_mem hx]
          omega
        obtain ⟨C,hC,hp⟩ := ih (fun U hu V hv => h U (hsub hu) V (hsub hv)) hle
        refine ⟨insert L C, (card_insert_le _ _).trans (Nat.succ_le_succ hC), fun U hu => ?_⟩
        by_cases he : U = X
        · exact ⟨L,mem_insert_self _ _,hc,he.symm ▸ hL.trans inter_subset_left⟩
        by_cases he' : U = Y
        · exact ⟨L,mem_insert_self _ _,hc,he'.symm ▸ hL.trans inter_subset_right⟩
        obtain ⟨D,hD,hp'⟩ := hp U (mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hu⟩⟩)
        exact ⟨D,mem_insert_of_mem hD,hp'⟩
      · obtain ⟨L,hL,hc⟩ := subrow (h X hx X hx)
        refine ⟨{L},by simp,fun U hu => ⟨L,mem_singleton_self _,hc,?_⟩⟩
        have : U = X := by
          by_contra hn
          exact hmore ⟨U,mem_erase.mpr ⟨hn,hu⟩⟩
        rw [this]
        exact hL.trans inter_subset_left
    · rw [not_nonempty_iff_eq_empty.mp hem]
      exact Cost.empty _ _

lemma within {W X Y : Row} (hw : W.card = 5)
    (hx : X ∈ W.powersetCard 4) (hy : Y ∈ W.powersetCard 4) :
    3 ≤ (X ∩ Y).card := by
  obtain ⟨hs,hx'⟩ := mem_powersetCard.mp hx
  obtain ⟨ht,hy'⟩ := mem_powersetCard.mp hy
  have he := card_le_card (union_subset hs ht)
  have := card_union_add_card_inter X Y
  omega

lemma cost_expansion (hs : Uniform 5 S) : Cost 3 (expansion S) (3*S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa [expansion] using Cost.empty 3 0
  | @insert W S hw ih =>
    have h5 := hs W (mem_insert_self _ _)
    have h1 := touching_cost (fun _ hx _ hy => within h5 hx hy) 3 (by
      rw [card_powersetCard,h5]; decide)
    have h2 := ih (hs.down (subset_insert _ _))
    rw [card_insert_of_notMem hw, Nat.mul_succ, Nat.add_comm, expansion, biUnion_insert]
    exact h1.union h2

lemma size_le (hs : Uniform 5 S) (hp : Packing 3 S) :
    S.card ≤ nu 3 (expansion S) := by
  have hx : ∀ W ∈ S, ∃ U : Row, U ⊆ W ∧ U.card = 4 :=
    fun W hw => subrow (by rw [hs W hw]; decide)
  choose! f hf hc using hx
  have hsep : ∀ W ∈ S, ∀ V ∈ S, W ≠ V → (f W ∩ f V).card < 3 := by
    intro W hw V hv hne
    exact (card_le_card (inter_subset_inter (hf _ hw) (hf _ hv))).trans_lt (hp _ hw _ hv hne)
  have hinj : Set.InjOn f (↑S : Set Row) := by
    intro W hw V hv he
    by_contra hn
    have hh := hsep W hw V hv hn
    rw [he,inter_self,hc _ hv] at hh
    omega
  rw [← card_image_of_injOn hinj]
  apply le_nu
  · exact image_subset_iff.mpr fun W hw => expansion_mem.mpr ⟨W,hw,hf _ hw,hc _ hw⟩
  · intro X hX Y hY hne
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hX
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hY
    exact hsep W hw V hv (fun he => hne (congrArg f he))

theorem Blocks.good (h : Blocks F b) : Good F := by
  obtain ⟨S,_,hs,hp,rfl⟩ := h
  exact (cost_expansion hs).mono (Nat.mul_le_mul_left 3 (size_le hs hp))

end TightFamilies
