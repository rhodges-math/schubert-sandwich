import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicDefs
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.SlotsFinal

/-! # Tests layer: the arm's slot vector is the Sturm slot vector

For a strict pair `(P, Q)` (`Q ≠ 0`, `deg Q < deg P`) and arm data `D` that is correct on the rows
`j ≤ deg Q` (`SturmArmData.Valid`), the Boolean slot vector `D.slot q (deg P) (deg Q) t` of
`sturmLogic` is `sturmSlotSign` with head `orderedEvaluationSign (head t)` and values `N_j(t)`.
-/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial BigOperators

/-- Arm data computed from the integer pair `(P, Q)`, the frame size and the head values. -/
structure SturmArmData.Valid (D : SturmArmData) (P Q : ℤ[X]) (size n : ℕ) (head : ℕ → ℤ)
    : Prop where
  zD : ∀ j ≤ Q.natDegree, D.zD j = decide ((integerRemainderFrame P Q j size).det ≠ 0)
  tD : ∀ j ≤ Q.natDegree, D.tD j = decide ((integerRemainderFrame P Q j size).det < 0)
  zN : ∀ t < 2, ∀ j ≤ Q.natDegree,
    D.zN t j = decide ((integerRemainderNumerator P Q j size).eval (t : ℤ) ≠ 0)
  tN : ∀ t < 2, ∀ j ≤ Q.natDegree,
    D.tN t j = decide ((integerRemainderNumerator P Q j size).eval (t : ℤ) < 0)
  tC : ∀ j ≤ Q.natDegree, ∀ k < n, D.tC j k = decide ((remainderCramerWordMatrix P Q j
    ((Q.natDegree - j) + (P.natDegree - j)) k size).det < 0)
  zP : ∀ t < 2, D.zP t = decide (head t ≠ 0)
  tP : ∀ t < 2, D.tP t = decide (head t < 0)
  lc : D.lc = decide (P.leadingCoeff < 0)

namespace SturmArmData

variable {D : SturmArmData} {P Q : ℤ[X]} {size n : ℕ} {head : ℕ → ℤ}

/-- The determinant flag of a valid record marks precisely a row of the Sturm chain. -/
theorem Valid.flag_eq (hV : D.Valid P Q size n head) (m : ℕ) :
    D.flag Q.natDegree m = sturmFlag P Q size m := by
  unfold flag sturmFlag
  by_cases hm : m ≤ Q.natDegree
  · rw [hV.zD m hm, decide_eq_true hm, Bool.true_and]
    simp [hm]
  · rw [decide_eq_false hm, Bool.false_and]
    simp [hm]

/-- The degree mask of a valid record marks the head and all present remainder rows. -/
theorem Valid.mask_eq (hV : D.Valid P Q size n head) (m : ℕ) :
    D.mask P.natDegree Q.natDegree m = sturmMask P Q size m := by
  unfold mask sturmMask
  rw [hV.flag_eq]

/-- The next masked degree above a present row identifies its predecessor in the chain. -/
theorem Valid.next_eq (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree) {j : ℕ}
    (hj : sturmFlag P Q size j = true) (s : ℕ) :
    D.next P.natDegree Q.natDegree j s = decide (s = sturmNextAbove P Q size j) := by
  have hjb := sturmFlag_le hj
  have hex : ∃ m, j < m ∧ sturmMask P Q size m = true :=
    ⟨P.natDegree, by omega, by simp [sturmMask]⟩
  have habove (m : ℕ) : D.above P.natDegree Q.natDegree j m = decide (j < m ∧ sturmMask P Q size m
    = true) := by
    unfold above; rw [hV.mask_eq]; simp
  unfold sturmNextAbove
  rw [dite_eq_left hex]
  apply Bool.eq_iff_iff.mpr
  unfold next
  simp only [habove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hs, hmin⟩
    apply le_antisymm
    · by_contra hc
      exact hmin ⟨Nat.find hex, lt_of_not_ge hc, Nat.find_spec hex⟩
    · exact Nat.find_min' hex hs
  · rintro rfl
    refine ⟨Nat.find_spec hex, ?_⟩
    rintro ⟨m', hm', hspec⟩
    exact Nat.find_min hex hm' hspec

/-- Next masked degree is in `(j, deg P]`. -/
theorem nextAbove_bounds (hlt : Q.natDegree < P.natDegree) {j : ℕ} (hj : sturmFlag P Q size j
    = true) :
    j < sturmNextAbove P Q size j ∧ sturmNextAbove P Q size j ≤ P.natDegree := by
  have hjb := sturmFlag_le hj
  have hex : ∃ m, j < m ∧ sturmMask P Q size m = true :=
    ⟨P.natDegree, by omega, by simp [sturmMask]⟩
  unfold sturmNextAbove
  rw [dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨by omega, by simp [sturmMask]⟩⟩

private theorem parity3 (x y z : Bool) :
    decide (((if x = true then 1 else 0) + ((if y = true then 1 else 0) + (if z = true then 1
      else 0))) % 2 = 1)
      = (x ^^ y ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- The step parity is the exclusive-or of the leading sign, determinant sign and Cramer sign. -/
theorem Valid.stepParity_eq (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree)
    {q : ℕ} (hn : n = 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) {j : ℕ} (hj : sturmFlag P Q size j = true) :
    D.stepParity q P.natDegree Q.natDegree j =
      (D.lc ^^ D.tD j ^^ sturmCramerNeg P Q size j (sturmNextAbove P Q size j)) := by
  obtain ⟨h1, h2⟩ := nextAbove_bounds (size := size) hlt hj
  have hjb := sturmFlag_le hj
  let f : ℕ → ℕ := fun s => if D.stepTerm q P.natDegree Q.natDegree j s then 1 else 0
  have hsub : ({0, 2 ^ q - 1, sturmNextAbove P Q size j} : Finset ℕ) ⊆ Finset.range (2 ^ q) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_range]
    omega
  have hzero : ∀ s ∈ Finset.range (2 ^ q),
      s ∉ ({0, 2 ^ q - 1, sturmNextAbove P Q size j} : Finset ℕ) → f s = 0 := by
    intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hnx := hV.next_eq hlt hj s
    rw [decide_eq_false hs.2.2] at hnx
    simp only [f, stepTerm, hs.1, hs.2.1, ↓reduceIte, hnx, Bool.and_false, Bool.false_and]
    rfl
  unfold stepParity
  change decide ((∑ s ∈ Finset.range (2 ^ q), f s) % 2 = 1) = _
  rw [← Finset.sum_subset hsub hzero]
  have hne1 : (0 : ℕ) ∉ ({2 ^ q - 1, sturmNextAbove P Q size j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  have hne2 : 2 ^ q - 1 ∉ ({sturmNextAbove P Q size j} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  have hf0 : D.stepTerm q P.natDegree Q.natDegree j 0 = D.lc := by simp [stepTerm]
  have hf1 : D.stepTerm q P.natDegree Q.natDegree j (2 ^ q - 1) = D.tD j := by
    simp only [stepTerm, show 2 ^ q - 1 ≠ 0 by omega, ↓reduceIte]
  have hf2 : D.stepTerm q P.natDegree Q.natDegree j (sturmNextAbove P Q size j) =
      sturmCramerNeg P Q size j (sturmNextAbove P Q size j) := by
    have hnx := hV.next_eq hlt hj (sturmNextAbove P Q size j)
    rw [decide_eq_true rfl] at hnx
    have hk : (Q.natDegree - j) + (P.natDegree - sturmNextAbove P Q size j) < n := by
      rw [hn]; omega
    simp only [stepTerm, show sturmNextAbove P Q size j ≠ 0 by omega,
      show sturmNextAbove P Q size j ≠ 2 ^ q - 1 by omega, ↓reduceIte, hnx, Bool.and_true]
    rw [decide_eq_true (⟨h1, h2⟩ : j < sturmNextAbove P Q size j ∧
      sturmNextAbove P Q size j ≤ P.natDegree), Bool.true_and, hV.tC j hjb _ hk]
    rfl
  simp only [f, hf0, hf1, hf2]
  exact parity3 _ _ _

/-- A valid record's step flag equals the mathematical negative-step indicator. -/
theorem Valid.step_eq (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree)
    {q : ℕ} (hn : n = 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) (j : ℕ) :
    D.step q P.natDegree Q.natDegree j = sturmStepNeg P Q size j := by
  unfold step sturmStepNeg
  rw [hV.flag_eq]
  by_cases hj : sturmFlag P Q size j = true
  · rw [hj, Bool.true_and, Bool.true_and, hV.stepParity_eq hlt hn ha2 hab hj, hV.lc,
      hV.tD j (sturmFlag_le hj)]
    unfold sturmDetNeg
    cases decide (P.leadingCoeff < 0) <;> cases decide ((integerRemainderFrame P Q j
      size).det < 0) <;>
      cases sturmCramerNeg P Q size j (sturmNextAbove P Q size j) <;> rfl
  · rw [Bool.eq_false_iff.mpr hj, Bool.false_and, Bool.false_and]

/-- The prefix count in descending degree order counts negative steps above the addressed row. -/
theorem Valid.count_eq (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree)
    {q : ℕ} (hn : n = 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) {j : ℕ} (hj : j < 2 ^ q) :
    D.count q P.natDegree Q.natDegree (2 ^ q - 1 - j) = sturmCountAbove P Q size (2 ^ q) j := by
  unfold count sturmCountAbove
  rw [Finset.card_filter]
  rw [← Finset.sum_range_reflect (fun m => if j < m ∧ sturmStepNeg P Q size m = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [hV.step_eq hlt hn ha2 hab]
  have hiff : k < 2 ^ q - 1 - j ↔ j < 2 ^ q - 1 - k := by omega
  simp only [hiff]

private theorem parity_add_one (c : ℕ) : decide ((c + 1) % 2 = 1) = !decide (c % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, Nat.add_mod]

/-- For the head row the parity bit is the complement of the sign at the chosen endpoint. -/
theorem Valid.posParity_head (hV : D.Valid P Q size n head) {q : ℕ} (hn6 : 6 ≤ 2 ^ q) {t : ℕ}
    (ht : t < 2) :
    D.posParity q P.natDegree Q.natDegree t P.natDegree = !decide (head t < 0) := by
  unfold posParity
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ q = 6 + k := ⟨2 ^ q - 6, by omega⟩
  rw [hk, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range k, D.posValue q P.natDegree Q.natDegree t P.natDegree
    (6 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : 6 + x ≠ 0 ∧ 6 + x ≠ 1 := by omega
    simp [posValue, hx.2]
  rw [htail, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, posValue, ↓reduceIte]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
    show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, one_ne_zero, ↓reduceIte, add_zero,
    hV.tP t ht]
  rw [parity_add_one]
  cases decide (head t < 0) <;> rfl

/-- The row parity combines numerator positivity with the leading and determinant sign
corrections. -/
theorem Valid.posParity_row (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree)
    {q : ℕ} (hn : n = 2 ^ q) (hn6 : 6 ≤ 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) {t j : ℕ} (ht : t < 2)
    (hj : j < 2 ^ q) (hja : j ≠ P.natDegree) (hjb : j ≤ Q.natDegree)
    (hv : (integerRemainderNumerator P Q j size).eval (t : ℤ) ≠ 0) :
    D.posParity q P.natDegree Q.natDegree t j =
      (decide (0 < (integerRemainderNumerator P Q j size).eval (t : ℤ)) ^^
        (sturmLeadNeg P Q size (2 ^ q) j ^^ sturmDetNeg P Q size j)) := by
  unfold posParity
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ q = 6 + k := ⟨2 ^ q - 6, by omega⟩
  have hcount := hV.count_eq hlt hn ha2 hab hj
  rw [hk] at hcount ⊢
  rw [Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range k, D.posValue q P.natDegree Q.natDegree t j (6 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : 6 + x ≠ 0 ∧ 6 + x ≠ 1 ∧ 6 + x ≠ 2 ∧ 6 + x ≠ 3 ∧ 6 + x ≠ 4 ∧ 6 + x ≠ 5 := by omega
    simp [posValue, hja, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  rw [htail, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, posValue, hja, ↓reduceIte]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide,
    show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
    show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, one_ne_zero, ↓reduceIte]
  rw [← hk] at hcount ⊢
  rw [hcount, hV.step_eq hlt hn ha2 hab, hV.lc, hV.tD j hjb, hV.tN t ht j hjb, parity_add_one,
    parity_add_ite, parity_add_ite, parity_add_ite, parity_add_ite]
  unfold sturmLeadNeg sturmDetNeg
  have hpos : decide (0 < (integerRemainderNumerator P Q j size).eval (t : ℤ)) =
      !decide ((integerRemainderNumerator P Q j size).eval (t : ℤ) < 0) := by
    rcases lt_trichotomy ((integerRemainderNumerator P Q j size).eval (t : ℤ)) 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · exact absurd h hv
    · simp [h, not_lt.mpr h.le]
  rw [hpos]
  cases decide (sturmCountAbove P Q size (2 ^ q) j % 2 = 1) <;>
    cases sturmStepNeg P Q size j <;> cases decide (P.leadingCoeff < 0) <;>
    cases decide ((integerRemainderFrame P Q j size).det < 0) <;>
    cases decide ((integerRemainderNumerator P Q j size).eval (t : ℤ) < 0) <;> rfl

/-- **Slot identity.** -/
theorem Valid.slot_eq (hV : D.Valid P Q size n head) (hlt : Q.natDegree < P.natDegree)
    {q : ℕ} (hn : n = 2 ^ q) (hn6 : 6 ≤ 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) {t : ℕ} (ht : t < 2)
    (i : Fin (2 ^ q)) :
    D.slot q P.natDegree Q.natDegree t i =
      sturmSlotSign P Q size (2 ^ q) (orderedEvaluationSign ((head t : ℤ) : ℚ))
        (fun j => (integerRemainderNumerator P Q j size).eval (t : ℤ)) (2 ^ q - 1 - i.val) := by
  set j := 2 ^ q - 1 - i.val with hjdef
  have hj : j < 2 ^ q := by omega
  unfold slot sturmSlotSign present
  rw [← hjdef]
  by_cases hja : j = P.natDegree
  · rw [ite_eq_left hja, ite_eq_left hja, hV.zP t ht]
    rw [hja, hV.posParity_head hn6 ht]
    unfold orderedEvaluationSign
    by_cases h0 : head t = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Int.cast_eq_zero]
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [h, h0, not_lt.mpr h.le]
      · simp [h, h0, not_lt.mpr h.le]
  · rw [ite_eq_right hja, ite_eq_right hja, hV.flag_eq]
    by_cases hf : sturmFlag P Q size j = true
    · have hjb := sturmFlag_le hf
      rw [hf, ite_eq_left rfl, Bool.true_and, hV.zN t ht j hjb]
      unfold sturmValueSign
      by_cases hv : (integerRemainderNumerator P Q j size).eval (t : ℤ) = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        rw [hV.posParity_row hlt hn hn6 ha2 hab ht hj hja hjb hv]
        simp [hv]
    · rw [Bool.eq_false_iff.mpr hf, Bool.false_and]
      simp

/-- **Arm variation.** The variation of the arm's slot vector is that of the Sturm sign list of
`(P, Q)` at `t` with its head replaced by the sign of `head t`. -/
theorem Valid.variation_eq (hV : D.Valid P Q size n head)
    (hlt : Q.natDegree < P.natDegree) (hs : P.natDegree + Q.natDegree ≤ size)
    {q : ℕ} (hn : n = 2 ^ q) (hn6 : 6 ≤ 2 ^ q) (ha2 : P.natDegree + 2 ≤ 2 ^ q)
    (hab : P.natDegree + Q.natDegree ≤ 2 ^ q) {t : ℕ} (ht : t < 2) :
    signVariation (List.ofFn (D.slot q P.natDegree Q.natDegree t)) =
      signVariation (orderedEvaluationSign ((head t : ℤ) : ℚ) ::
        (orderedSturmSignList (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          ((t : ℤ) : ℚ)).tail) := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hlt
  rw [sturmSlot_variation (N := 2 ^ q) hP (Or.inr hlt) hs (by omega) _ (t : ℤ) _
    (fun j _ => rfl)]
  congr 1
  congr 1
  funext i
  exact hV.slot_eq hlt hn hn6 ha2 hab ht i

end SturmArmData

end RelativizedClasses
