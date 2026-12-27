import HereditaryMean

/-! A triangular scan of the list of four-sets, with one comparison
per unordered pair. The check implies there are no repeated rows. -/
namespace TightFamilies.Design
open Finset
set_option autoImplicit false

variable {n : ℕ}

def checkRows : List (Finset (Fin n)) → Bool
  | [] => true
  | X :: L => decide (X.card = 4) &&
    L.all (fun Y => decide ((X ∩ Y).card < 3)) && checkRows L

theorem data_of_check (L : List (Finset (Fin n))) (h : checkRows L = true) :
    L.toFinset.card = L.length ∧
    (∀ X ∈ L.toFinset, X.card = 4) ∧
    (∀ X ∈ L.toFinset, ∀ Y ∈ L.toFinset, X ≠ Y → (X ∩ Y).card < 3) := by
  induction L with
  | nil => simp
  | cons X L ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨hx,hp⟩,ht⟩ := h
    obtain ⟨hc,hu,hq⟩ := ih ht
    have H : X ∉ L.toFinset := by
      intro hxL
      have hh := hp X (List.mem_toFinset.mp hxL)
      rw [inter_self,hx] at hh
      omega
    rw [List.toFinset_cons,List.length_cons,card_insert_of_notMem H,hc]
    refine ⟨rfl,?_,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hx
      · exact hu _ ha
    · intro A ha B hb hne
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (hne rfl).elim
      · exact hp B (List.mem_toFinset.mp hb')
      · rw [inter_comm]
        exact hp A (List.mem_toFinset.mp ha')
      · exact hq _ ha' _ hb' hne

end TightFamilies.Design
