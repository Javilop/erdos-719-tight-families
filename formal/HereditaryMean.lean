import HereditaryEnd
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

namespace TightFamilies.Design
open Finset
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

abbrev BlocksOn (n : ℕ) := Finset (Finset (Fin n))

def allFour (n : ℕ) : BlocksOn n := (univ : Finset (Fin n)).powersetCard 4

def hit (F : Family) (e : Fin n ↪ ℕ) (X : Finset (Fin n)) : ℕ :=
  if X.map e ∈ F then 1 else 0

lemma overlap (F : Family) (e : Fin n ↪ ℕ) (B : BlocksOn n) :
    (∑ X ∈ B, hit F e X) = ((B.map (mapEmbedding e).toEmbedding) ∩ F).card := by
  let G := fun U : Row => if U ∈ F then (1:ℕ) else 0
  have he : (∑ X ∈ B, hit F e X) = ∑ U ∈ B.map (mapEmbedding e).toEmbedding, G U := by
    rw [sum_map]; rfl
  rw [he]
  simp only [G, sum_boole, Nat.cast_id, filter_mem_eq_inter]

lemma all_hits {F : Family} (hf : Uniform 4 F) {e : Fin n ↪ ℕ}
    (he : univ.map e = points F) :
    (∑ X ∈ allFour n, hit F e X) = F.card := by
  rw [overlap,allFour,← powersetCard_map,he]
  have sub : F ⊆ (points F).powersetCard 4 := by
    intro U hU
    exact mem_powersetCard.mpr ⟨fun _ ha => mem_points.mpr ⟨U,hU,ha⟩,hf _ hU⟩
  rw [inter_eq_right.mpr sub]

lemma pack_hits {F : Family} {B : BlocksOn n}
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card < 3) (e : Fin n ↪ ℕ) :
    (∑ X ∈ B, hit F e X) ≤ nu 3 F := by
  rw [overlap]
  apply le_nu (inter_subset_right)
  intro U hu V hv ne
  obtain ⟨X,hX,rfl⟩ := mem_map.mp (mem_inter.mp hu).1
  obtain ⟨Y,hY,rfl⟩ := mem_map.mp (mem_inter.mp hv).1
  change (X.map e ∩ Y.map e).card < 3
  rw [← map_inter,card_map]
  exact hp _ hX _ hY (fun eq => ne (by rw [eq]))

/-- The sum over all permutations has the same value at every four-set. -/
lemma transitive_hits (F : Family) (e : Fin n ↪ ℕ) (X Y : Finset (Fin n))
    (h : X.card = Y.card) :
    (∑ σ : Equiv.Perm (Fin n), hit F (σ.toEmbedding.trans e) X) =
    (∑ σ : Equiv.Perm (Fin n), hit F (σ.toEmbedding.trans e) Y) := by
  obtain ⟨τ,rfl⟩ := Equiv.Perm.exists_map_finset_eq Y X h.symm
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_
  intro σ
  unfold hit
  rw [map_map]
  rfl

theorem averaging (F : Family) (hf : Uniform 4 F) (hn : (points F).card = n)
    (B : BlocksOn n) (hu : ∀ X ∈ B, X.card = 4)
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card < 3) :
    F.card * B.card ≤ nu 3 F * n.choose 4 := by
  let a : Fin n ≃ ↥(points F) := Fintype.equivOfCardEq (by simp [hn])
  let e : Fin n ↪ ℕ := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ points F))
  have maps : (univ : Finset (Fin n)).map e = points F := by
    unfold e
    rw [← map_map, univ_map_equiv_to_embedding]
    exact attach_map_val
  let val := fun (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) =>
    hit F (σ.toEmbedding.trans e) X
  have row : ∀ σ, (∑ X ∈ allFour n, val σ X) = F.card := by
    intro σ
    exact all_hits hf (by rw [← map_map, univ_map_equiv_to_embedding, maps])
  have rowB : ∀ σ, (∑ X ∈ B, val σ X) ≤ nu 3 F := fun _ => pack_hits hp _
  by_cases hnB : B.Nonempty
  · obtain ⟨Z,hZ⟩ := hnB
    let k := ∑ σ, val σ Z
    have col : ∀ X, X.card = 4 → (∑ σ, val σ X) = k :=
      fun X hx => transitive_hits _ _ X Z (hx.trans (hu Z hZ).symm)
    have h₁ : Fintype.card (Equiv.Perm (Fin n)) * F.card = n.choose 4 * k := by
      calc
        _ = ∑ σ, ∑ X ∈ allFour n, val σ X := (sum_const_nat (fun σ _ => row σ)).symm
        _ = ∑ X ∈ allFour n, ∑ σ, val σ X := sum_comm
        _ = (allFour n).card * k := sum_const_nat (fun X hx => col X (mem_powersetCard.mp hx).2)
        _ = _ := by simp [allFour]
    have h₂ : B.card * k ≤ Fintype.card (Equiv.Perm (Fin n)) * nu 3 F := by
      calc
        _ = ∑ X ∈ B, ∑ σ, val σ X := (sum_const_nat (fun X hx => col X (hu X hx))).symm
        _ = ∑ σ, ∑ X ∈ B, val σ X := sum_comm
        _ ≤ ∑ _ : Equiv.Perm (Fin n), nu 3 F := sum_le_sum (fun σ _ => rowB σ)
        _ = _ := sum_const_nat (fun _ _ => rfl)
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Equiv.Perm (Fin n)))
    rw [← Nat.mul_assoc,h₁,← Nat.mul_assoc,Nat.mul_comm (n.choose 4) k,
      Nat.mul_right_comm k,Nat.mul_comm k B.card]
    exact Nat.mul_le_mul_right _ h₂
  · simp [not_nonempty_iff_eq_empty.mp hnB]

end TightFamilies.Design
