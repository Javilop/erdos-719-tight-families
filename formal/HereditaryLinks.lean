import HereditaryBase

/-!
Project at v and lift back. The two costs to be combined are
the number of chosen triples and the number of purchased pairs.
The second cost need only cover the outside neighbours.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

def link (F : Family) (v : ℕ) : Family :=
  (F.filter (v ∈ ·)).image (fun U => U.erase v)

def liftAt (v : ℕ) (Q : Family) := Q.image (insert v)

noncomputable def outside (T Q : Family) : Family :=
  (T \ Q).filter fun U => ∃ V ∈ Q, 2 ≤ (U ∩ V).card

noncomputable def untouched (F P : Family) : Family :=
  F.filter fun U => ∀ V ∈ P, (U ∩ V).card < 3

def Alternative (F : Family) (v : ℕ) (q : Row) : Prop :=
  ∃ x ∉ insert v q, insert x q ∈ F

variable {F P Q T : Family} {q U : Row} {v c : ℕ}

lemma link_mem : q ∈ link F v ↔ v ∉ q ∧ insert v q ∈ F := by
  constructor
  · intro h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    obtain ⟨hf,hv⟩ := mem_filter.mp hU
    exact ⟨notMem_erase _ _, by rwa [insert_erase hv]⟩
  · rintro ⟨hv,hf⟩
    exact mem_image.mpr ⟨insert v q,mem_filter.mpr ⟨hf,mem_insert_self _ _⟩,erase_insert hv⟩

lemma link_uniform (hf : Uniform 4 F) : Uniform 3 (link F v) := by
  intro t ht
  obtain ⟨hv,hu⟩ := link_mem.mp ht
  have he := hf _ hu
  rw [card_insert_of_notMem hv] at he
  omega

lemma lift_sub (hs : Q ⊆ link F v) : liftAt v Q ⊆ F :=
  image_subset_iff.mpr fun _ h => (link_mem.mp (hs h)).2

lemma lift_card (hs : Q ⊆ link F v) : (liftAt v Q).card = Q.card := by
  apply card_image_of_injOn
  intro X hx Y hy he
  have hh := congrArg (fun U : Row => U.erase v) he
  change (insert v X : Row).erase v = (insert v Y : Row).erase v at hh
  rwa [erase_insert (link_mem.mp (hs hx)).1,erase_insert (link_mem.mp (hs hy)).1] at hh

lemma lift_packing (hp : Packing 2 Q) : Packing 3 (liftAt v Q) := by
  intro X hx Y hy hne
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
  rw [← insert_inter_distrib]
  exact (card_insert_le _ _).trans_lt
    (Nat.succ_lt_succ (hp _ ha _ hb (fun he => hne (congrArg (insert v) he))))

lemma remains : U ∈ untouched F P ↔ U ∈ F ∧ ∀ V ∈ P, (U ∩ V).card < 3 :=
  mem_filter

lemma removed (hu : U ∈ F \ untouched F (liftAt v Q)) :
    U ∈ F ∧ ∃ q ∈ Q, 3 ≤ (U ∩ insert v q).card := by
  obtain ⟨hf,hn⟩ := mem_sdiff.mp hu
  refine ⟨hf,?_⟩
  by_contra hb
  apply hn
  refine remains.mpr ⟨hf,fun V hv => ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  exact lt_of_not_ge (fun h => hb ⟨q,hq,h⟩)

lemma projected (hx : v ∈ U) (h : 3 ≤ (U ∩ insert v q).card)
    (hv : v ∉ q) : 2 ≤ (U.erase v ∩ q).card := by
  have he : U.erase v ∩ q = U ∩ q := by
    ext x
    simp only [mem_inter,mem_erase]
    constructor
    · exact fun hz => ⟨hz.1.2,hz.2⟩
    · exact fun hz => ⟨⟨fun he => hv (he ▸ hz.2),hz.1⟩,hz.2⟩
  rw [he]
  rw [inter_insert_of_mem hx] at h
  have := card_insert_le v (U ∩ q)
  omega

lemma no_center (hx : v ∉ U) (h : 3 ≤ (U ∩ insert v q).card)
    (hc : q.card = 3) : q ⊆ U := by
  have he : U ∩ insert v q = U ∩ q := by
    ext x
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨hU,hv|hq⟩
      · exact False.elim (hx (hv ▸ hU))
      · exact ⟨hU,hq⟩
    · exact fun hz => ⟨hz.1,Or.inr hz.2⟩
  rw [he] at h
  have eq := eq_of_subset_of_card_le inter_subset_right (hc.le.trans h)
  exact eq ▸ (inter_subset_left : U ∩ q ⊆ U)

lemma alternative_of_no_center (hf : Uniform 4 F) (hu : U ∈ F) (hx : v ∉ U)
    (h : 3 ≤ (U ∩ insert v q).card) (hc : q.card = 3) : Alternative F v q := by
  obtain ⟨x,hU,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show q.card < U.card by rw [hf _ hu,hc]; decide)
  have he := eq_of_subset_of_card_le (insert_subset hU (no_center hx h hc))
    (by rw [card_insert_of_notMem hn,hf _ hu,hc])
  exact ⟨x,by simp [hn,show x ≠ v from fun h' => hx (h' ▸ hU)],by rwa [he]⟩

lemma pay_lift {C : Family} {t : Row} (hv : v ∈ U) (ht : t ∈ C)
    (hc : t.card = 2) (hs : t ⊆ U.erase v) :
    ∃ l ∈ liftAt v C, l.card = 3 ∧ l ⊆ U := by
  have hn : v ∉ t := fun h => notMem_erase _ _ (hs h)
  exact ⟨insert v t,mem_image_of_mem _ ht,by rw [card_insert_of_notMem hn,hc],
    insert_subset hv (hs.trans (erase_subset _ _))⟩

theorem deletion_cost (hf : Uniform 4 F) (hs : Q ⊆ link F v)
    (hc : Cost 2 (outside (link F v) Q) c) :
    Cost 3 (F \ untouched F (liftAt v Q)) (Q.card + c) := by
  obtain ⟨C,hC,hp⟩ := hc
  refine ⟨Q ∪ liftAt v C, (card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hC) _), fun U hU => ?_⟩
  obtain ⟨hu,q,hq,ht⟩ := removed hU
  have h3 := link_uniform hf q (hs hq)
  by_cases hv : v ∈ U
  · have hl : U.erase v ∈ link F v := mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,hv⟩,rfl⟩
    by_cases hq' : U.erase v ∈ Q
    · exact ⟨_,mem_union_left _ hq',link_uniform hf _ hl,erase_subset _ _⟩
    · have h2 := projected hv ht (link_mem.mp (hs hq)).1
      obtain ⟨t,htt,htc,hts⟩ := hp (U.erase v)
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hl,hq'⟩,q,hq,h2⟩)
      obtain ⟨l,h1,h2⟩ := pay_lift hv htt htc hts
      exact ⟨l,mem_union_right _ h1,h2⟩
  · exact ⟨q,mem_union_left _ hq,h3,no_center hv ht h3⟩

/-- Without an alternative the three labels through v pay for the entire
closed neighbourhood of v + q. -/
theorem cheap_single (hf : Uniform 4 F) (hl : q ∈ link F v) (hn : ¬ Alternative F v q) :
    Cost 3 (F \ untouched F (liftAt v {q})) 3 := by
  have h3 := link_uniform hf q hl
  have hcard : (q.powersetCard 2).card = 3 := by rw [card_powersetCard,h3]; decide
  refine ⟨liftAt v (q.powersetCard 2),card_image_le.trans hcard.le,fun U hU => ?_⟩
  obtain ⟨hu,t,ht,h⟩ := removed hU
  obtain rfl := mem_singleton.mp ht
  have hv : v ∈ U := by
    by_contra hh
    exact hn (alternative_of_no_center hf hu hh h h3)
  obtain ⟨p,hp,hpc⟩ := subrow (projected hv h (link_mem.mp hl).1)
  exact pay_lift hv (mem_powersetCard.mpr ⟨hp.trans inter_subset_right,hpc⟩)
    hpc (hp.trans inter_subset_left)

lemma singleton_cost (T : Family) (hq : q.card = 3) : Cost 2 (outside T {q}) 3 := by
  refine ⟨q.powersetCard 2,by rw [card_powersetCard,hq]; decide,fun U hU => ?_⟩
  obtain ⟨_,t,ht,h⟩ := mem_filter.mp hU
  obtain rfl := mem_singleton.mp ht
  obtain ⟨p,hp,hpc⟩ := subrow h
  exact ⟨p,mem_powersetCard.mpr ⟨hp.trans inter_subset_right,hpc⟩,hpc,hp.trans inter_subset_left⟩

end TightFamilies
