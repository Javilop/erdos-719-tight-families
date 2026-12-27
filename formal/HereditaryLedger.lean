import HereditaryTen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Numerical part of the support reduction. Ledger is an interface for the
book and single-replacement bounds. These inputs are stated explicitly.
All deductions from the inequalities are over the natural numbers.
-/

namespace TightFamilies
open Finset
open scoped Classical
set_option autoImplicit false

def Ledger (n m B : ℕ) : Prop :=
  ∃ b l s a z k C : ℕ,
    b+s+a+z = m ∧ l ≤ b ∧ 3*b+s ≤ m ∧ (0 < a → 3*b+s+1 ≤ m) ∧
    (2 ≤ k → 6*l+k+2 ≤ 2*m) ∧ C ≤ a ∧ C ≤ 3*k ∧ 2*C ≤ a+k ∧
    B ≤ 12*m + 4*b + (n-10)*l + 2*s + C

variable {n m B : ℕ}

lemma Ledger.range (h : Ledger n m B) (hm : m ≤ 23)
    (hlo : n*23 ≤ B) : n ≤ 15 ∧ (n = 15 → m = 23) := by
  obtain ⟨b,l,s,a,z,k,C,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  have he := Nat.mul_le_mul_left (n-10) (show l ≤ 7 by omega)
  omega

lemma Ledger.fourteen (h : Ledger 14 m B) (hm : m ≤ 23) : B ≤ 342 := by
  obtain ⟨b,l,s,a,z,k,C,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  omega

lemma Ledger.fifteen (h : Ledger 15 m B) (hm : m ≤ 23) : B ≤ 348 := by
  obtain ⟨b,l,s,a,z,k,C,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  omega

end TightFamilies
