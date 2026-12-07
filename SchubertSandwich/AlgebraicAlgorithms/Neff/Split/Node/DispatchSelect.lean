import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchOne
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Mux

/-! # Constant-one record, found-bit select, small-degree branch, appended selection bits -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The constant-one record is a node record of the polynomial `1`. -/
theorem neffOneRecord_node {n B : ℕ} (hB : 0 < B) : NeffNodeRecord n B neffOneRecord 1 where
  imag_zero j := neffOneRecord_coeff_im j
  coeff_eq j := by
    rw [GaussianScaledPolynomial.readCoeff_value_re, neffOneRecord_coeff_re,
      neffOneRecord_denominator]
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Polynomial.coeff_one]
  natDegree_le := by
    change (C _ : GaussianNumerator[X]).natDegree ≤ n
    rw [natDegree_C]
    exact Nat.zero_le _
  real_lt j := by
    rw [neffOneRecord_coeff_re]
    have := Nat.one_lt_two_pow hB.ne'
    split_ifs <;> simp
    omega
  denominator_lt := by
    rw [neffOneRecord_denominator]
    exact Nat.one_lt_two_pow hB.ne'

/-- The gate producing bit `i` of the constant-one record. -/
def oneRecordGate (q i : ℕ) : AddressedGate :=
  if i = 0 then .constant true else .constant (decide (i = gaussianCoefficientCapacity q))

/-- The gate returns the addressed bit of the constant unit polynomial record. -/
theorem oneRecordGate_eval (q : ℕ) (read : ℕ → Bool) (i : Fin (scaledPolynomialRecordWidth q)) :
    (oneRecordGate q i.val).eval read = scaledPolynomialRecordBits (q := q) neffOneRecord i := by
  rw [neffOneRecord_bits]
  unfold oneRecordGate neffOneBit
  by_cases h : i.val = 0
  · rw [ite_eq_left h]
    simp [AddressedGate.eval, h]
  · rw [ite_eq_right h]
    simp [AddressedGate.eval, h]

/-- **Small-degree branch**: the record, then the constant-one record. -/
def smallBranchRoute (q wire : ℕ) : AddressedGate :=
  if wire < scaledPolynomialRecordWidth q then .copy wire
  else oneRecordGate q (wire - scaledPolynomialRecordWidth q)

/-- Carry a degree-zero or degree-one input beside a constant unit child. -/
abbrev smallBranch (q : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).routeInto
    (bitSource (2 * scaledPolynomialRecordWidth q)) (smallBranchRoute q)

/-- The small-degree branch outputs the original record followed by the unit polynomial record. -/
theorem smallBranch_contents (q : ℕ) (input : Fin (scaledPolynomialRecordWidth q) → Bool)
    (m : Fin (2 * scaledPolynomialRecordWidth q)) :
    (smallBranch q).contents input (smallBranch q).depth m.val =
      carryInputs input (scaledPolynomialRecordBits (q := q) neffOneRecord) m := by
  rw [LayerSchedule.routeInto_contents]
  refine (bitSource_contents _ m).trans ?_
  unfold smallBranchRoute carryInputs
  by_cases h : m.val < scaledPolynomialRecordWidth q
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    exact bitSource_contents input ⟨m.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h]
    exact oneRecordGate_eval q _ ⟨m.val - scaledPolynomialRecordWidth q, by have := m.isLt; omega⟩

/-- Route the found bit, the two records, and two constant-one records into the word mux. -/
def foundSelectRoute (q f wire : ℕ) : AddressedGate :=
  if wire = 0 then .copy (2 * scaledPolynomialRecordWidth q + f)
  else if wire < 1 + 2 * scaledPolynomialRecordWidth q then .copy (wire - 1)
  else if wire < 1 + 3 * scaledPolynomialRecordWidth q then
    oneRecordGate q (wire - 1 - 2 * scaledPolynomialRecordWidth q)
  else oneRecordGate q (wire - 1 - 3 * scaledPolynomialRecordWidth q)

/-- **Found-bit select**: both records if the found bit (result `f` of `F`) is set, else two
constant-one records. -/
abbrev foundSelect (A B F : LayerSchedule) (q f : ℕ) : LayerSchedule :=
  ((A.parallelPair B).parallelPair F).routeInto
    (wordMuxSchedule (2 * scaledPolynomialRecordWidth q)) (foundSelectRoute q f)

/-- The found flag selects the two factor records or two unit records. -/
theorem foundSelect_contents (A B F : LayerSchedule) (q f : ℕ)
    (hBL : B.literalCount = A.literalCount) (hFL : F.literalCount = A.literalCount)
    (hAR : A.resultCount = scaledPolynomialRecordWidth q)
    (hBR : B.resultCount = scaledPolynomialRecordWidth q) (hf : f < F.resultCount)
    (input : Fin A.literalCount → Bool) (found : Bool)
    (outA outB : Fin (scaledPolynomialRecordWidth q) → Bool)
    (hA : ∀ m : Fin (scaledPolynomialRecordWidth q), A.contents input A.depth m.val = outA m)
    (hB : ∀ m : Fin (scaledPolynomialRecordWidth q),
      B.contents (input ∘ Fin.cast hBL) B.depth m.val = outB m)
    (hF : F.contents (input ∘ Fin.cast hFL) F.depth f = found)
    (m : Fin (2 * scaledPolynomialRecordWidth q)) :
    (foundSelect A B F q f).contents input (foundSelect A B F q f).depth m.val =
      if found then carryInputs outA outB m
      else carryInputs (scaledPolynomialRecordBits (q := q) neffOneRecord)
        (scaledPolynomialRecordBits (q := q) neffOneRecord) m := by
  let AB := A.parallelPair B
  let P := AB.parallelPair F
  have hABR : AB.resultCount = 2 * scaledPolynomialRecordWidth q := by
    change A.resultCount + B.resultCount = _
    omega
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun i : Fin (wordMuxSchedule (2 * scaledPolynomialRecordWidth q)).literalCount =>
      (foundSelectRoute q f i.val).eval (P.contents input P.depth)) =
      wordMuxInputs found (carryInputs outA outB)
        (carryInputs (scaledPolynomialRecordBits (q := q) neffOneRecord)
          (scaledPolynomialRecordBits (q := q) neffOneRecord)) := by
    funext i
    have hi : i.val < 1 + 2 * (2 * scaledPolynomialRecordWidth q) := i.isLt
    unfold foundSelectRoute wordMuxInputs
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, dite_eq_left h0, AddressedGate.eval]
      rw [show 2 * scaledPolynomialRecordWidth q + f = AB.resultCount + f by omega]
      exact (LayerSchedule.parallelPair_right_contents AB F hFL input hf).trans hF
    · rw [ite_eq_right h0, dite_eq_right h0]
      by_cases h1 : i.val < 1 + 2 * scaledPolynomialRecordWidth q
      · have h1' : i.val - 1 < 2 * scaledPolynomialRecordWidth q := by omega
        rw [ite_eq_left h1, dite_eq_left h1', AddressedGate.eval,
          LayerSchedule.parallelPair_left_contents AB F hFL input (by rw [hABR]; exact h1')]
        unfold carryInputs
        by_cases h2 : i.val - 1 < scaledPolynomialRecordWidth q
        · rw [dite_eq_left h2,
            LayerSchedule.parallelPair_left_contents A B hBL input (by rw [hAR]; exact h2)]
          exact hA ⟨i.val - 1, h2⟩
        · rw [dite_eq_right h2]
          have h3 : i.val - 1 - scaledPolynomialRecordWidth q < B.resultCount := by rw [hBR]; omega
          have e := LayerSchedule.parallelPair_right_contents A B hBL input h3
          rw [show A.resultCount + (i.val - 1 - scaledPolynomialRecordWidth q) = i.val - 1 by
            rw [hAR]; omega] at e
          exact e.trans (hB ⟨_, by omega⟩)
      · have h1' : ¬ i.val - 1 < 2 * scaledPolynomialRecordWidth q := by omega
        rw [ite_eq_right h1, dite_eq_right h1']
        unfold carryInputs
        by_cases h2 : i.val < 1 + 3 * scaledPolynomialRecordWidth q
        · have h2' : i.val - 1 - 2 * scaledPolynomialRecordWidth q < scaledPolynomialRecordWidth
            q := by
            omega
          rw [ite_eq_left h2, dite_eq_left h2']
          exact oneRecordGate_eval q _ ⟨_, h2'⟩
        · have h2' : ¬ i.val - 1 - 2 * scaledPolynomialRecordWidth q < scaledPolynomialRecordWidth
            q := by
            omega
          rw [ite_eq_right h2, dite_eq_right h2']
          refine (oneRecordGate_eval q _ ⟨i.val - 1 - 3 * scaledPolynomialRecordWidth q, by
            omega⟩).trans ?_
          exact congrArg _ (Fin.ext (by simp only; omega))
  rw [hnext, ← LayerSchedule.eval_eq_contents (wordMuxSchedule (2 * scaledPolynomialRecordWidth
    q)) _ m,
    wordMuxSchedule_eval]

/-- **Appended selection bits**: the input record, then the results of `sel` on it. -/
abbrev appendSchedule (sel : LayerSchedule) (W : ℕ) : LayerSchedule :=
  (bitSource W).parallelPair sel

/-- Appending a schedule keeps the input word as a prefix of its output. -/
theorem appendSchedule_contents (sel : LayerSchedule) {W R : ℕ} (hL : sel.literalCount = W)
    (hR : sel.resultCount = R) (input : Fin W → Bool) (f : Fin R → Bool)
    (hf : ∀ j : Fin R, sel.contents (input ∘ Fin.cast hL) sel.depth j.val = f j)
    (i : Fin (W + R)) :
    (appendSchedule sel W).contents input (appendSchedule sel W).depth i.val =
      if h : i.val < W then input ⟨i.val, h⟩ else f ⟨i.val - W, by have := i.isLt; omega⟩ := by
  by_cases h : i.val < W
  · rw [dite_eq_left h,
      LayerSchedule.parallelPair_left_contents (bitSource W) sel hL input (i := i.val) h]
    exact bitSource_contents input ⟨i.val, h⟩
  · rw [dite_eq_right h]
    have h1 : i.val - W < sel.resultCount := by rw [hR]; have := i.isLt; omega
    have e := LayerSchedule.parallelPair_right_contents (bitSource W) sel hL input h1
    rw [show (bitSource W).resultCount + (i.val - W) = i.val by change W + _ = _; omega] at e
    exact e.trans (hf ⟨i.val - W, by have := i.isLt; omega⟩)

end RelativizedClasses
