import HereditaryPacking12
import HereditaryPacking13
import HereditaryPacking14

/-! The three inequalities previously grouped as DesignBounds now follow
by averaging the three explicit designs. Only the four named inputs of
the hereditary argument remain. -/
namespace TightFamilies
open Finset
open Design
set_option autoImplicit false

theorem design_bounds : DesignBounds := by
  intro F h
  refine ⟨fun h₁ => ?_,fun h₂ => ?_,fun h₃ => ?_⟩
  · obtain ⟨hc,hu,hp⟩ := data_of_check blocks12 data12
    have H := averaging F h h₁ _ hu hp
    rw [hc,size12,show Nat.choose 12 4 = 495 by decide] at H
    exact H
  · obtain ⟨hc,hu,hp⟩ := data_of_check blocks13 data13
    have H := averaging F h h₂ _ hu hp
    rw [hc,size13,show Nat.choose 13 4 = 715 by decide] at H
    exact H
  · obtain ⟨hc,hu,hp⟩ := data_of_check blocks14 data14
    have H := averaging F h h₃ _ hu hp
    rw [hc,size14,show Nat.choose 14 4 = 1001 by decide] at H
    exact H

theorem hereditary_and_extra (P : PointLemma) (TD : ThroughTen) (PB : Profiles)
    (SL : SmallLinks) :
    EqualityThrough 23 ∧
    (∀ F : Family, Uniform 4 F → nu 3 F ≤ 24 → Good F) ∧
    (∀ F : Family, Uniform 4 F → nu 3 F ≤ 23 → Sharp F → Blocks F (nu 3 F)) ∧
    (∀ F : Family, MinimalFailure F →
      25 ≤ nu 3 F ∧ LinkTest F ∧
      (∀ v Q, Q ⊆ link F v → Packing 2 Q → Q.Nonempty →
        nu 3 F - Q.card ≤ 23 → ¬ Cost 2 (outside (link F v) Q) (2*Q.card+1))) := by
  have E := hereditary_twenty_three P TD PB SL design_bounds
  exact ⟨E, fun _ => through_succ P E, fun _ => equality_all P E,
    fun _ h => ⟨large_failure P E h,h.links,fun _ _ => extra_unit P E h⟩⟩

end TightFamilies
