import HereditaryPivot

/-! The through-ten deletion input forces the first link lower bound. -/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

/-- TD deletes the packing alone and retains all its neighbours. -/
def ThroughTen : Prop :=
  ∀ T : Family, Uniform 3 T → nu 2 T ≤ 10 →
    ∃ Q ⊆ T, Packing 2 Q ∧ Q.card = nu 2 T ∧ Cost 2 (T \ Q) (2*Q.card)

variable {T F Q : Family} {q : Row} {v c s : ℕ}

lemma outside_sub : outside T Q ⊆ T \ Q := filter_subset _ _

lemma p_pos (ht : T.Nonempty) : 0 < nu 2 T := by
  obtain ⟨q,hq⟩ := ht
  have hh := le_nu (k := 2) (singleton_subset_iff.mpr hq) Packing.singleton
  rwa [card_singleton] at hh

theorem eleven (TD : ThroughTen) (hf : Uniform 4 F) (hl : LinkTest F)
    (ht : (link F v).Nonempty) : 11 ≤ nu 2 (link F v) := by
  by_contra hb
  obtain ⟨Q,hs,hp,he,hc⟩ := TD _ (link_uniform hf) (by omega : nu 2 (link F v) ≤ 10)
  have hn := card_pos.mp (he.symm ▸ p_pos ht : 0 < Q.card)
  exact hl v Q hs hp hn (hc.sub outside_sub)

lemma MinimalFailure.links (h : MinimalFailure F) : LinkTest F :=
  fun _ _ hs hp hn => h.basic hs hp hn

end TightFamilies
