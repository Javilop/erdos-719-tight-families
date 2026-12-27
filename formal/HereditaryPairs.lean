import HereditaryProfile

/-!
The graph at the pair vu is obtained by taking first the link at v,
then the link at u. A matching is a packing with threshold one.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def edgeOutside (G J : Family) : Family :=
  (G \ J).filter fun X => ∃ Y ∈ J, 1 ≤ (X ∩ Y).card

def NoReduction (T : Family) : Prop :=
  ∀ (u : ℕ) (J : Family), J ⊆ link T u → Packing 1 J → J.Nonempty →
    ¬ Cost 1 (edgeOutside (link T u) J) J.card

variable {F T J : Family} {q X : Row} {u v : ℕ}

lemma edge_size (ht : Uniform 3 T) (hq : q ∈ link T u) : q.card = 2 := by
  obtain ⟨hu,hh⟩ := link_mem.mp hq
  have he := ht _ hh
  rw [card_insert_of_notMem hu] at he
  omega

lemma lift_matching (hp : Packing 1 J) : Packing 2 (liftAt u J) := by
  intro X hx Y hy hne
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
  rw [← insert_inter_distrib]
  exact (card_insert_le _ _).trans_lt
    (Nat.succ_lt_succ (hp _ ha _ hb (fun he => hne (congrArg (insert u) he))))

lemma edge_cost (ht : Uniform 3 T) (hs : J ⊆ link T u)
    (hc : Cost 1 (edgeOutside (link T u) J) J.card) :
    Cost 2 (outside T (liftAt u J)) (2*(liftAt u J).card) := by
  obtain ⟨C,hC,hp⟩ := hc
  rw [lift_card hs,show 2*J.card = J.card + J.card by omega]
  refine ⟨J ∪ liftAt u C,(card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hC) _), fun X hx => ?_⟩
  obtain ⟨hh,V,hv,h2⟩ := mem_filter.mp hx
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hh
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  have hq2 := edge_size ht (hs hq)
  by_cases hu : u ∈ X
  · have hl : X.erase u ∈ link T u := mem_image.mpr ⟨X,mem_filter.mpr ⟨hx',hu⟩,rfl⟩
    have hj : X.erase u ∉ J := by
      intro h
      exact hn (mem_image.mpr ⟨_,h,insert_erase hu⟩)
    have hnu := (link_mem.mp (hs hq)).1
    have he : X.erase u ∩ q = X ∩ q := by
      ext t
      simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun h' => hnu (h' ▸ h.2),h.1⟩,h.2⟩⟩
    rw [inter_insert_of_mem hu] at h2
    have hc' := card_insert_le u (X ∩ q)
    have h1 : 1 ≤ (X.erase u ∩ q).card := by rw [he]; omega
    obtain ⟨t,htt,hcard,hsub⟩ := hp (X.erase u)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hl,hj⟩,q,hq,h1⟩)
    have hn' : u ∉ t := fun h => notMem_erase _ _ (hsub h)
    exact ⟨insert u t,mem_union_right _ (mem_image_of_mem _ htt),
      by rw [card_insert_of_notMem hn',hcard],insert_subset hu (hsub.trans (erase_subset _ _))⟩
  · have he : X ∩ insert u q = X ∩ q := by
      ext t
      simp only [mem_inter,mem_insert]
      constructor
      · rintro ⟨hx,h|h⟩
        · exact False.elim (hu (h ▸ hx))
        · exact ⟨hx,h⟩
      · exact fun hz => ⟨hz.1,Or.inr hz.2⟩
    rw [he] at h2
    have heq := eq_of_subset_of_card_le inter_subset_right (hq2.le.trans h2)
    exact ⟨q,mem_union_left _ hq,hq2,heq ▸ (inter_subset_left : X ∩ q ⊆ X)⟩

theorem pair_test (hf : Uniform 4 F) (hl : LinkTest F) : NoReduction (link F v) := by
  intro u J hs hp hn hc
  exact hl v _ (lift_sub hs) (lift_matching hp) (lift_nonempty u hn)
    (edge_cost (link_uniform hf) hs hc)

end TightFamilies
