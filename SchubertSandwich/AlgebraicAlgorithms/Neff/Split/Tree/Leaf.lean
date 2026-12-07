import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Mux

/-! # The leaf stage: one node record to one padded output slot

Active bit iff the node is linear; then the record `(-num_0, 0, den)` of its root `-P.coeff 0`.
Inactive slots are all zero (`neffRealSplitRecordBit none`). -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The selected stream: active flag, negated constant word, zero word, denominator word,
each masked by `f1`. -/
def leafRightGate (q m : ℕ) : AddressedGate :=
  if m = 0 then .copy 0
  else if m < 1 + 2 ^ q then .conj 0 (1 + m)
  else if m < 1 + 2 * 2 ^ q then .constant false
  else .conj 0 (2 + leafNegCount q + gaussianCoefficientCapacity q + (m - 1 - 2 * 2 ^ q))

/-- Selector `f2` (any high coefficient), the all-zero stream, then the masked record stream. -/
def leafMuxRoute (q wire : ℕ) : AddressedGate :=
  if wire = 0 then .copy 1
  else if wire < 1 + neffRealSplitRecordWidth q then .constant false
  else leafRightGate q (wire - 1 - neffRealSplitRecordWidth q)

/-- The leaf schedule on one node record. -/
abbrev leafSchedule (q : ℕ) : LayerSchedule :=
  (leafFrame q).routeInto (wordMuxSchedule (neffRealSplitRecordWidth q)) (leafMuxRoute q)

/-- The leaf output record of a node: the monic root of a linear node, nothing otherwise. -/
noncomputable def neffLeafRecord (rec : GaussianScaledPolynomial) (P : ℚ[X]) : Option
    GaussianFraction :=
  if P.natDegree = 1 then some ⟨-(rec.numerator.coeff 0).re, 0, rec.denominator,
    rec.denominator_pos⟩
  else none

/-- A polynomial has degree one exactly when its linear term is its highest nonzero term. -/
theorem natDegree_eq_one_iff_coeff (P : ℚ[X]) :
    P.natDegree = 1 ↔ P.coeff 1 ≠ 0 ∧ ¬ ∃ j, 2 ≤ j ∧ P.coeff j ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hP : P ≠ 0 := by
        rintro rfl
        simp at h
      have := Polynomial.leadingCoeff_ne_zero.mpr hP
      rwa [Polynomial.leadingCoeff, h] at this
    · rintro ⟨j, hj, hc⟩
      have := Polynomial.le_natDegree_of_ne_zero hc
      omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      by_contra hc
      have hj' : 1 < j := by exact_mod_cast hj
      exact h2 ⟨j, hj', hc⟩
    · exact Polynomial.le_natDegree_of_ne_zero h1

private theorem modularBit_zero' {W : ℕ} (i : Fin W) : modularBit (0 : ZMod (2 ^ W)) i = false := by
  simp [modularBit]

section Leaf

variable {q n B : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]}

/-- The leaf circuit gives the bits of the optional linear-root record. -/
theorem leafSchedule_contents (hq : 0 < q) (hn : n < 2 ^ q) (hB : B < 2 ^ q)
    (h : NeffNodeRecord n B rec P) (j : Fin (neffRealSplitRecordWidth q)) :
    (leafSchedule q).contents (scaledPolynomialRecordBits rec) (leafSchedule q).depth j.val =
      neffRealSplitRecordBit (neffLeafRecord rec P) j := by
  classical
  let F := (leafFrame q).contents (scaledPolynomialRecordBits rec) (leafFrame q).depth
  have hF0 : F 0 = decide (P.coeff 1 ≠ 0) := leafFrame_f1 hq hB h
  have hF1 : F 1 = decide (∃ j, 2 ≤ j ∧ P.coeff j ≠ 0) := by
    have e := leafFrame_f2 hn hB h
    convert e
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun i : Fin (wordMuxSchedule (neffRealSplitRecordWidth q)).literalCount =>
      (leafMuxRoute q i.val).eval F) =
      wordMuxInputs (F 1) (fun _ => false) (fun m => (leafRightGate q m.val).eval F) := by
    funext i
    unfold leafMuxRoute wordMuxInputs
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, dite_eq_left h0, AddressedGate.eval]
    · rw [ite_eq_right h0, dite_eq_right h0]
      by_cases hl : i.val < 1 + neffRealSplitRecordWidth q
      · rw [ite_eq_left hl, dite_eq_left (by omega), AddressedGate.eval]
      · rw [ite_eq_right hl, dite_eq_right (by omega)]
  rw [hnext, ← LayerSchedule.eval_eq_contents (wordMuxSchedule _) _ j, wordMuxSchedule_eval]
  have hdeg := natDegree_eq_one_iff_coeff P
  unfold neffLeafRecord neffRealSplitRecordBit
  by_cases hlin : P.natDegree = 1
  · rw [ite_eq_left hlin]
    have hc1 := (hdeg.mp hlin).1
    have hhigh := (hdeg.mp hlin).2
    have e0 : F 0 = true := by rw [hF0]; simpa using hc1
    have e1 : F 1 = false := by rw [hF1]; simpa using hhigh
    rw [e1, ite_eq_right (by decide)]
    simp only
    unfold leafRightGate
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0, dite_eq_left hj0, AddressedGate.eval, e0]
    · rw [ite_eq_right hj0, dite_eq_right hj0]
      have hjR : j.val < 1 + 3 * 2 ^ q := j.isLt
      by_cases hA : j.val < 1 + 2 ^ q
      · rw [ite_eq_left hA, AddressedGate.eval, e0, Bool.true_and]
        let b : Fin (2 ^ q) := ⟨j.val - 1, by omega⟩
        have hb := leafFrame_neg (q := q) (rec := rec) b
        rw [show 1 + j.val = 2 + b.val by simp only [b]; omega]
        refine hb.trans ?_
        have hr := gaussianFractionRecordBits_at (q := q)
          (⟨-(rec.numerator.coeff 0).re, 0, rec.denominator, rec.denominator_pos⟩
            : GaussianFraction)
          ⟨0, by decide⟩ b
        refine Eq.symm ((Eq.trans ?_ hr).trans ?_)
        · exact congrArg _ (Fin.ext (by simp [b]))
        · simp [gaussianFractionInputWord]
      · rw [ite_eq_right hA]
        by_cases hB2 : j.val < 1 + 2 * 2 ^ q
        · rw [ite_eq_left hB2, AddressedGate.eval]
          let b : Fin (2 ^ q) := ⟨j.val - 1 - 2 ^ q, by omega⟩
          have hr := gaussianFractionRecordBits_at (q := q)
            (⟨-(rec.numerator.coeff 0).re, 0, rec.denominator, rec.denominator_pos⟩
              : GaussianFraction)
            ⟨1, by decide⟩ b
          refine Eq.symm ((Eq.trans ?_ hr).trans ?_)
          · exact congrArg _ (Fin.ext (by simp [b]; omega))
          · simp [gaussianFractionInputWord, modularBit_zero']
        · rw [ite_eq_right hB2, AddressedGate.eval, e0, Bool.true_and]
          let b : Fin (2 ^ q) := ⟨j.val - 1 - 2 * 2 ^ q, by omega⟩
          have hm : gaussianCoefficientCapacity q + b.val < scaledPolynomialRecordWidth q := by
            simp only [scaledPolynomialRecordWidth]
            exact Nat.add_lt_add_left b.isLt _
          have hrec := leafFrame_record (q := q) (rec := rec)
            ⟨gaussianCoefficientCapacity q + b.val, hm⟩
          have hden := scaledPolynomialRecordBits_denominator (q := q) rec b
          rw [show 2 + leafNegCount q + gaussianCoefficientCapacity q + (j.val - 1 - 2 * 2 ^ q) =
            2 + leafNegCount q + (gaussianCoefficientCapacity q + b.val) by simp only [b]; omega]
          refine hrec.trans (hden.trans ?_)
          have hr := gaussianFractionRecordBits_at (q := q)
            (⟨-(rec.numerator.coeff 0).re, 0, rec.denominator, rec.denominator_pos⟩
              : GaussianFraction)
            ⟨2, by decide⟩ b
          refine Eq.symm ((Eq.trans ?_ hr).trans ?_)
          · exact congrArg _ (Fin.ext (by simp [b]; omega))
          · simp [gaussianFractionInputWord]
  · rw [ite_eq_right hlin]
    simp only
    by_cases hf1 : F 1 = true
    · rw [ite_eq_left hf1]
    · rw [ite_eq_right hf1]
      have hhigh : ¬ ∃ j, 2 ≤ j ∧ P.coeff j ≠ 0 := by
        intro hx
        apply hf1
        rw [hF1]
        simpa using hx
      have hc1 : P.coeff 1 = 0 := by
        by_contra hc
        exact hlin (hdeg.mpr ⟨hc, hhigh⟩)
      have e0 : F 0 = false := by rw [hF0]; simpa using hc1
      unfold leafRightGate
      split_ifs <;> simp [AddressedGate.eval, e0]

end Leaf

end RelativizedClasses
