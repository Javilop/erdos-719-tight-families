import Init

/-!
# Simultaneous choice for the packing price estimates

This checks the code argument of §§3–4 in PACKING-PRICES.md. Label the
inside point xᵢ and the outside point yᵢ by i in their respective sets.
Give all other points fresh distinct natural numbers outside the index
set. Within each set, names are injective. For a replacement with exterior
addition w and interior omission q at position i, the code is (w,q).

Neither coordinate equals i. Privacy excludes equal coordinates at the
other indexed positions. Unindexed inside and outside names are disjoint.
The translation from actual rows to these hypotheses is a written step.
The proofs below use only Lean's standard library.
-/

namespace PackingPrices
set_option autoImplicit false

abbrev Code := Nat × Nat
def Valid (i : Nat) (u : Code) : Prop :=
  u.1 ≠ i ∧ u.2 ≠ i ∧ u.1 ≠ u.2

def Pair (i : Nat) (u v : Code) : Prop :=
  Valid i u ∧ Valid i v ∧
  ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2))

def Clash (i j : Nat) (u v : Code) : Prop :=
  (u.1 = v.1 ∧ u.2 = j ∧ v.2 = i) ∨
  (u.1 = j ∧ v.1 = i ∧ u.2 = v.2)

variable {i j k l : Nat} {a b b' c c' d d' : Code}

/-- The intersection of two omitted pairs inside a four-set has the same
size as the intersection of the retained pairs. Count all coincidences of
omissions and of exterior points. If i = j the two fixed names coincide
both inside and outside, giving two contributions. -/
def shared (i j : Nat) (u v : Code) : Nat :=
  2 * (if i = j then 1 else 0) +
  (if u.2 = j then 1 else 0) + (if v.2 = i then 1 else 0) +
  (if u.2 = v.2 then 1 else 0) + (if u.1 = j then 1 else 0) +
  (if v.1 = i then 1 else 0) + (if u.1 = v.1 then 1 else 0)

theorem clash_iff_shared (hij : i ≠ j) (ha : Valid i a) (hb : Valid j b) :
    Clash i j a b ↔ 3 ≤ shared i j a b := by
  unfold Clash
  rw [shared, ite_eq_right hij]
  unfold Valid at *
  split <;> split <;> split <;> split <;> split <;> split <;> grind

/-- At one position the two options always share one exterior point
and at least one interior point. This checks the additional coincidence. -/
theorem pair_iff_shared (ha : Valid i a) (hb : Valid i b) (hne : a ≠ b) :
    Pair i a b ↔ 3 ≤ shared i i a b := by
  unfold Pair
  rw [shared, ite_eq_left rfl, ite_eq_right ha.2.1, ite_eq_right hb.2.1,
    ite_eq_right ha.1, ite_eq_right hb.1]
  split <;> split <;> grind

private theorem symmetric (h : ¬ Clash i j a b) : ¬ Clash j i b a := by
  unfold Clash at *
  grind

/-- An option cannot block both members of the same pair. -/
theorem singleBlock (ha : Valid i a) (hb : Pair j b b')
    (h : Clash i j a b) : ¬ Clash i j a b' := by
  unfold Pair Valid at *
  unfold Clash at *
  grind

theorem chooseTwo (ha : Valid i a) (hb : Pair j b b') :
    ∃ B, (B = b ∨ B = b') ∧ ¬ Clash i j a B ∧ Valid j B := by
  by_cases h : Clash i j a b
  · exact ⟨b', .inr rfl, singleBlock ha hb h, hb.2.1⟩
  exact ⟨b, .inl rfl, h, hb.1⟩

private def Hit (i j : Nat) (a b b' : Code) :=
  Clash i j a b ∨ Clash i j a b'

private theorem survivors (ha : Valid i a) (hb : Pair j b b')
    (h : Hit i j a b b') :
    ∃ X B, Pair j X B ∧ Clash i j a X ∧ ¬ Clash i j a B ∧ (B = b ∨ B = b') := by
  cases h with
  | inl bad => exact ⟨b,b',hb,bad,singleBlock ha hb bad,.inr rfl⟩
  | inr bad =>
    have rev : Pair j b' b := by unfold Pair at *; grind
    exact ⟨b',b,rev,bad,singleBlock ha rev bad,.inl rfl⟩

/-- If the singleton hits two positions, their survivors are compatible. -/
private theorem survivorsCompatible (hij : i ≠ j) (ha : Valid i a)
    (hb : Pair j b b') (hc : Pair k c c')
    (ab : Clash i j a b) (ac : Clash i k a c) :
    ¬ Clash j k b' c' := by
  unfold Pair Valid at *
  unfold Clash at *
  grind

/-- The selected singleton and the two survivors cannot together rule
out both choices at a fourth position. -/
private theorem fourthFree (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (ha : Valid i a)
    (hb : Pair j b b') (hc : Pair k c c') (hd : Pair l d d')
    (ab : Clash i j a b) (ac : Clash i k a c) :
    ¬ ((Clash i l a d ∨ Clash j l b' d ∨ Clash k l c' d) ∧
       (Clash i l a d' ∨ Clash j l b' d' ∨ Clash k l c' d')) := by
  unfold Pair Valid at *
  unfold Clash at *
  grind

/-- A fixed option and two pairs at three distinct positions. -/
theorem chooseThree (hij : i ≠ j)
    (ha : Valid i a) (hb : Pair j b b') (hc : Pair k c c') :
    ∃ B C, (B = b ∨ B = b') ∧ (C = c ∨ C = c') ∧
      ¬ Clash i j a B ∧ ¬ Clash i k a C ∧ ¬ Clash j k B C := by
  by_cases ac : Hit i k a c c'
  · obtain ⟨y,C,hy,badC,hC,eC⟩ := survivors ha hc ac
    by_cases ab : Hit i j a b b'
    · obtain ⟨x,B,hx,badB,hB,eB⟩ := survivors ha hb ab
      exact ⟨B,C,eB,eC,hB,hC,survivorsCompatible hij ha hx hy badB badC⟩
    obtain ⟨B,eB,hB,_⟩ := chooseTwo hy.2.1 hb
    exact ⟨B,C,eB,eC,by unfold Hit at ab; grind,hC,symmetric hB⟩
  obtain ⟨B,eB,hB,vB⟩ := chooseTwo ha hb
  obtain ⟨C,eC,hC,_⟩ := chooseTwo vB hc
  exact ⟨B,C,eB,eC,hB,by unfold Hit at ac; grind,hC⟩

/-- The selected codes are actual entries of the three supplied pairs.
The six non-conflict conditions include the fixed code at position i. -/
def Selection (i j k l : Nat) (a b b' c c' d d' : Code) :=
  ∃ B C D, (B = b ∨ B = b') ∧ (C = c ∨ C = c') ∧ (D = d ∨ D = d') ∧
    ¬ Clash i j a B ∧ ¬ Clash i k a C ∧ ¬ Clash i l a D ∧
    ¬ Clash j k B C ∧ ¬ Clash j l B D ∧ ¬ Clash k l C D

private theorem swapBC (h : Selection i j k l a b b' c c' d d') :
    Selection i k j l a c c' b b' d d' := by
  obtain ⟨B,C,D,eB,eC,eD,hB,hC,hD,hBC,hBD,hCD⟩ := h
  exact ⟨C,B,D,eC,eB,eD,hC,hB,hD,symmetric hBC,hCD,hBD⟩

private theorem swapCD (h : Selection i j k l a b b' c c' d d') :
    Selection i j l k a b b' d d' c c' := by
  obtain ⟨B,C,D,eB,eC,eD,hB,hC,hD,hBC,hBD,hCD⟩ := h
  exact ⟨B,D,C,eB,eD,eC,hB,hD,hC,hBD,hBC,symmetric hCD⟩

private theorem doubleHit (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (ha : Valid i a)
    (hb : Pair j b b') (hc : Pair k c c') (hd : Pair l d d')
    (ab : Hit i j a b b') (ac : Hit i k a c c') :
    Selection i j k l a b b' c c' d d' := by
  obtain ⟨x,B,hx,badB,hB,eB⟩ := survivors ha hb ab
  obtain ⟨y,C,hy,badC,hC,eC⟩ := survivors ha hc ac
  have hBC := survivorsCompatible hij ha hx hy badB badC
  have hD := fourthFree hij hil hjk hjl hkl ha hx hy hd badB badC
  by_cases blocked : Clash i l a d ∨ Clash j l B d ∨ Clash k l C d
  · have clear : ¬ (Clash i l a d' ∨ Clash j l B d' ∨ Clash k l C d') :=
      fun h => hD ⟨blocked,h⟩
    exact ⟨B,C,d',eB,eC,.inr rfl,hB,hC,by grind,hBC,by grind,by grind⟩
  exact ⟨B,C,d,eB,eC,.inl rfl,hB,hC,by grind,hBC,by grind,by grind⟩

private theorem twoFree (hjk : j ≠ k) (ha : Valid i a)
    (hb : Pair j b b') (hc : Pair k c c') (hd : Pair l d d')
    (ac : ¬ Hit i k a c c') (ad : ¬ Hit i l a d d') :
    Selection i j k l a b b' c c' d d' := by
  obtain ⟨B,eB,hB,vB⟩ := chooseTwo ha hb
  obtain ⟨C,D,eC,eD,hBC,hBD,hCD⟩ := chooseThree hjk vB hc hd
  unfold Hit at ac ad
  exact ⟨B,C,D,eB,eC,eD,hB,by grind,by grind,hBC,hBD,hCD⟩

/-- A fixed option and three pairs at four distinct positions. -/
theorem chooseFour (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (ha : Valid i a)
    (hb : Pair j b b') (hc : Pair k c c') (hd : Pair l d d') :
    Selection i j k l a b b' c c' d d' := by
  by_cases ab : Hit i j a b b'
  · by_cases ac : Hit i k a c c'
    · exact doubleHit hij hil hjk hjl hkl ha hb hc hd ab ac
    by_cases ad : Hit i l a d d'
    · exact swapCD (doubleHit hij hik hjl hjk (Ne.symm hkl) ha hb hd hc ab ad)
    exact twoFree hjk ha hb hc hd ac ad
  by_cases ac : Hit i k a c c'
  · by_cases ad : Hit i l a d d'
    · exact swapBC (swapCD
        (doubleHit hik hij hkl (Ne.symm hjk) (Ne.symm hjl) ha hc hd hb ac ad))
    exact swapBC (twoFree (Ne.symm hjk) ha hc hb hd ab ad)
  exact swapCD (swapBC (twoFree (Ne.symm hjl) ha hd hb hc ab ac))

/-- A two-element list given by the overlap test at one position. -/
def Offered (i : Nat) (u v : Code) :=
  Valid i u ∧ Valid i v ∧ u ≠ v ∧ 3 ≤ shared i i u v

private theorem fromOffered (h : Offered i a b) : Pair i a b :=
  (pair_iff_shared h.1 h.2.1 h.2.2.1).mpr h.2.2.2

private theorem small (hij : i ≠ j) (ha : Valid i a) (hb : Valid j b)
    (h : ¬ Clash i j a b) : shared i j a b ≤ 2 := by
  have := mt (clash_iff_shared hij ha hb).mpr h
  omega

/-- Direct statement for the four-position case. Assumptions on the
two-element lists and all six pairwise tests use intersection counts. -/
theorem chooseByIntersection (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (ha : Valid i a)
    (hb : Offered j b b') (hc : Offered k c c') (hd : Offered l d d') :
    ∃ B C D, (B = b ∨ B = b') ∧ (C = c ∨ C = c') ∧ (D = d ∨ D = d') ∧
      shared i j a B ≤ 2 ∧ shared i k a C ≤ 2 ∧ shared i l a D ≤ 2 ∧
      shared j k B C ≤ 2 ∧ shared j l B D ≤ 2 ∧ shared k l C D ≤ 2 := by
  obtain ⟨B,C,D,eB,eC,eD,hB,hC,hD,hBC,hBD,hCD⟩ :=
    chooseFour hij hik hil hjk hjl hkl ha (fromOffered hb) (fromOffered hc) (fromOffered hd)
  have vB : Valid j B := eB.elim (fun h => h.symm ▸ hb.1) (fun h => h.symm ▸ hb.2.1)
  have vC : Valid k C := eC.elim (fun h => h.symm ▸ hc.1) (fun h => h.symm ▸ hc.2.1)
  have vD : Valid l D := eD.elim (fun h => h.symm ▸ hd.1) (fun h => h.symm ▸ hd.2.1)
  exact ⟨B,C,D,eB,eC,eD,small hij ha vB hB,small hik ha vC hC,small hil ha vD hD,
    small hjk vB vC hBC,small hjl vB vD hBD,small hkl vC vD hCD⟩

#print axioms clash_iff_shared
#print axioms pair_iff_shared
#print axioms symmetric
#print axioms singleBlock
#print axioms chooseTwo
#print axioms survivors
#print axioms survivorsCompatible
#print axioms fourthFree
#print axioms chooseThree
#print axioms swapBC
#print axioms swapCD
#print axioms doubleHit
#print axioms twoFree
#print axioms chooseFour
#print axioms fromOffered
#print axioms small
#print axioms chooseByIntersection

end PackingPrices
