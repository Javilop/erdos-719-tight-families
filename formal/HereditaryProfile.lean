import HereditaryPoints

/-!
Here the packing estimates enter as a local input. A cost function B
may depend on the maximum packing M. Even in the order-fifteen case
we do not assume there is one B working for all the packings.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

structure Profile (F M : Family) (B : ℕ → ℕ) : Prop where
  price : ∀ v ∈ points F, Cost 2 (link F v) (B v)
  total : Ledger (points F).card (nu 3 F) (∑ v ∈ points F, B v)
  clean : ∀ v ∈ points F, ∀ Q ⊆ link F v, Packing 2 Q →
    Q.card = nu 2 (link F v) → liftAt v Q ⊆ M →
    ∃ c : ℕ, 3*Q.card - 2*c ≤ B v ∧ Cost 2 (link F v \ Q) (3*Q.card - 3*c)

/-- Input from the clean-book prices and replacement estimates.
Sharp is only a lower bound. No hereditary or global upper bound enters. -/
def Profiles : Prop :=
  ∀ F : Family, Uniform 4 F → Sharp F → ∀ M ⊆ F, Packing 3 M →
    M.card = nu 3 F → ∃ B, Profile F M B

noncomputable def excess (F : Family) := ∑ v ∈ points F, (nu 2 (link F v) - 11)

variable {F M Q : Family} {B : ℕ → ℕ} {v : ℕ}

lemma Profile.lower (TD : ThroughTen) (hp : Profile F M B) (hf : Uniform 4 F)
    (hl : LinkTest F) (hv : v ∈ points F) :
    23 + 2 * (nu 2 (link F v) - 11) ≤ B v := by
  have he := eleven TD hf hl (link_ne hv)
  have ht := price_low hl hv
  have hs : 2*nu 2 (link F v) < B v :=
    lt_of_not_ge (fun hb => ht ((hp.price _ hv).mono hb))
  omega

lemma sum_floor {S : Row} {c : ℕ} (h : ∀ v ∈ S, c ≤ B v) :
    S.card*c ≤ ∑ v ∈ S, B v := by
  have he : (∑ _ ∈ S, c) = S.card*c := sum_const_nat (fun _ _ => rfl)
  rw [← he]
  exact sum_le_sum h

lemma Profile.sum_lower (TD : ThroughTen) (hp : Profile F M B) (hf : Uniform 4 F)
    (hl : LinkTest F) :
    (points F).card * 23 + 2 * excess F ≤ ∑ v ∈ points F, B v := by
  have he := sum_le_sum (s := points F) (fun v hv => hp.lower TD hf hl (v := v) hv)
  have hh : (∑ _ ∈ points F, (23 : ℕ)) = (points F).card*23 := sum_const_nat (fun _ _ => rfl)
  rwa [sum_add_distrib, hh, ← mul_sum] at he

/-- Extending all eleven lifts to a maximum packing at order fifteen.
The hereditary input is used on the actual untouched family. -/
lemma Tight.extension (h : Tight F) (hm : nu 3 F = 23)
    (hs : Q ⊆ link F v) (hp : Packing 2 Q) (he : Q.card = 11)
    (ht : Cost 2 (link F v) 23) :
    ∃ M ⊆ F, Packing 3 M ∧ M.card = nu 3 F ∧ liftAt v Q ⊆ M := by
  let P := liftAt v Q
  have hsub : P ⊆ F := lift_sub hs
  have hpack : Packing 3 P := lift_packing hp
  have hcard : P.card = Q.card := lift_card hs
  have hlow := Lower.remainder (d := 0) h.sharp
    (deletion_cost h.rows hs (ht.sub (outside_sub.trans sdiff_subset)))
    (h.hered _ stays)
  have hupper := extend_packing h.rows hsub hpack
  obtain ⟨R,hr,hrp,hsize⟩ := attains 3 (untouched F P)
  obtain ⟨hu,hc⟩ := Packing.union_card hpack hrp (h.rows.down hsub) (by
    intro X hx Y hy
    rw [inter_comm]
    exact (remains.mp (hr hy)).2 _ hx)
  change 3*nu 3 F+0 ≤ Q.card + 23 + 3*nu 3 (untouched F P) at hlow
  exact ⟨P ∪ R,union_subset hsub (hr.trans stays),hu,by omega,subset_union_left⟩

theorem no_fifteen (TD : ThroughTen) (PB : Profiles) (h : Tight F)
    (hl : LinkTest F) (hm : nu 3 F = 23) (hn : (points F).card = 15) : False := by
  obtain ⟨M,hs,hp,he⟩ := attains 3 F
  obtain ⟨B,hB⟩ := PB F h.rows h.sharp M hs hp he
  have hmax := hB.total
  rw [hn] at hmax
  have hcap := hmax.fifteen hm.le
  have hex : ∃ v ∈ points F, B v ≤ 23 := by
    by_contra hb
    have hu := sum_floor (S := points F) (c := 24) (B := B) (by
      intro v hv
      exact Nat.lt_of_not_ge (fun ht => hb ⟨v,hv,ht⟩))
    omega
  obtain ⟨v,hv,hv'⟩ := hex
  have h₁ := eleven TD h.rows hl (link_ne hv)
  have h₂ := hB.lower TD h.rows hl hv
  obtain ⟨Q,hq,hpk,heq⟩ := attains 2 (link F v)
  have h11 : Q.card = 11 := by omega
  obtain ⟨M',hs',hp',he',hin⟩ := h.extension hm hq hpk h11 ((hB.price v hv).mono hv')
  obtain ⟨B',hb'⟩ := PB F h.rows h.sharp M' hs' hp' he'
  obtain ⟨c,hc,hcost⟩ := hb'.clean v hv Q hq hpk heq hin
  have ht := hl v Q hq hpk (card_pos.mp (by omega))
  have hsav : 2*Q.card < 3*Q.card-3*c :=
    lt_of_not_ge (fun hh => ht ((hcost.sub outside_sub).mono hh))
  have hr := sum_floor (S := (points F).erase v) (c := 23) (B := B') (by
    intro w hw
    have := hb'.lower TD h.rows hl (mem_erase.mp hw).2
    omega)
  rw [card_erase_of_mem hv] at hr
  have hcnt := add_sum_erase (points F) B' hv
  have hmax' := hb'.total
  rw [hn] at hmax'
  have := hmax'.fifteen hm.le
  omega

end TightFamilies
