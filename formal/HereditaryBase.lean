import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Choose.Basic

/-!
Basic definitions for the four-set part of Reduction 1.
Points are natural numbers. The families and their members are finite.
A cover with budget n is an explicit existential witness. Its size may be
less than n, even when the displayed upper bound is sharp for other inputs.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Row := Finset ℕ
abbrev Family := Finset Row

def Uniform (r : ℕ) (F : Family) : Prop := ∀ U ∈ F, U.card = r

def Packing (k : ℕ) (P : Family) : Prop :=
  ∀ U ∈ P, ∀ V ∈ P, U ≠ V → (U ∩ V).card < k

def Pays (k : ℕ) (C F : Family) : Prop :=
  ∀ U ∈ F, ∃ t ∈ C, t.card = k ∧ t ⊆ U

def Cost (k : ℕ) (F : Family) (n : ℕ) : Prop :=
  ∃ C : Family, C.card ≤ n ∧ Pays k C F

/-- All packings, including the empty one. -/
noncomputable def candidates (k : ℕ) (F : Family) :=
  F.powerset.filter (Packing k)

lemma mem_candidates {k : ℕ} {F P : Family} :
    P ∈ candidates k F ↔ P ⊆ F ∧ Packing k P := by
  simp [candidates]

lemma maximum {k : ℕ} {F : Family} :
    ∃ P : Family, P ⊆ F ∧ Packing k P ∧ ∀ Q ⊆ F, Packing k Q → Q.card ≤ P.card := by
  have he : (candidates k F).Nonempty :=
    ⟨∅, mem_candidates.mpr ⟨empty_subset _, by simp [Packing]⟩⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image _ card he
  exact ⟨P,(mem_candidates.mp hP).1,(mem_candidates.mp hP).2,
    fun Q hQ hp => hmax Q (mem_candidates.mpr ⟨hQ,hp⟩)⟩

noncomputable def nu (k : ℕ) (F : Family) : ℕ :=
  (Classical.choose (maximum (k := k) (F := F))).card

lemma attains (k : ℕ) (F : Family) :
    ∃ P : Family, P ⊆ F ∧ Packing k P ∧ P.card = nu k F := by
  obtain ⟨h₁,h₂,_⟩ := Classical.choose_spec (maximum (k := k) (F := F))
  exact ⟨_,h₁,h₂,rfl⟩

variable {F G P Q C D : Family} {k r n m : ℕ}

lemma le_nu (hf : P ⊆ F) (hp : Packing k P) : P.card ≤ nu k F :=
  (Classical.choose_spec (maximum (k := k) (F := F))).2.2 P hf hp

lemma nu_mono (h : G ⊆ F) : nu k G ≤ nu k F := by
  obtain ⟨P,hg,hp,rfl'⟩ := attains k G
  exact rfl' ▸ le_nu (hg.trans h) hp

lemma Uniform.down (hF : Uniform r F) (h : G ⊆ F) : Uniform r G :=
  fun U hU => hF U (h hU)

lemma Cost.mono (h : Cost k F n) (hl : n ≤ m) : Cost k F m := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc.trans hl,h⟩

lemma Cost.sub (h : Cost k F n) (hg : G ⊆ F) : Cost k G n := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun U hU => h U (hg hU)⟩

lemma Cost.union (h : Cost k F n) (h' : Cost k G m) : Cost k (F ∪ G) (n+m) := by
  obtain ⟨C,hc,ht⟩ := h
  obtain ⟨D,hd,hs⟩ := h'
  refine ⟨C∪D,(card_union_le _ _).trans (Nat.add_le_add hc hd),fun U hu => ?_⟩
  rcases mem_union.mp hu with hf | hg
  · obtain ⟨t,htt,hp⟩ := ht U hf
    exact ⟨t,mem_union_left _ htt,hp⟩
  · obtain ⟨t,htt,hp⟩ := hs U hg
    exact ⟨t,mem_union_right _ htt,hp⟩

lemma Cost.empty (k n : ℕ) : Cost k ∅ n := ⟨∅,by simp,by simp [Pays]⟩

lemma subrow {U : Row} (h : k ≤ U.card) : ∃ t : Row, t ⊆ U ∧ t.card = k := by
  have hp : (U.powersetCard k).Nonempty := by
    rw [← card_pos,card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨t,ht⟩ := hp
  exact ⟨t,mem_powersetCard.mp ht⟩

lemma Packing.singleton {U : Row} : Packing k {U} := by simp [Packing]

lemma Packing.union_card (hp : Packing k P) (hq : Packing k Q)
    (hu : Uniform (k+1) P)
    (h : ∀ X ∈ P, ∀ Y ∈ Q, (X ∩ Y).card < k) :
    Packing k (P∪Q) ∧ (P∪Q).card = P.card + Q.card := by
  constructor
  · intro X hX Y hY hne
    rcases mem_union.mp hX with hx|hx <;> rcases mem_union.mp hY with hy|hy
    · exact hp X hx Y hy hne
    · exact h X hx Y hy
    · rw [inter_comm]
      exact h Y hy X hx
    · exact hq X hx Y hy hne
  · apply card_union_of_disjoint
    refine disjoint_left.mpr fun X hx hy => ?_
    have he := h X hx X hy
    rw [inter_self,hu X hx] at he
    omega

def Good (F : Family) : Prop := Cost 3 F (3 * nu 3 F)

def Sharp (F : Family) : Prop := ∀ C : Family, Pays 3 C F → 3 * nu 3 F ≤ C.card

def Hered (F : Family) : Prop := ∀ G ⊆ F, Good G

structure MinimalFailure (F : Family) : Prop where
  rows : Uniform 4 F
  bad : ¬ Good F
  proper : ∀ G ⊂ F, Good G

theorem MinimalFailure.nonempty (hf : MinimalFailure F) : F.Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  exact hf.bad (by rw [he]; exact Cost.empty _ _)

end TightFamilies
