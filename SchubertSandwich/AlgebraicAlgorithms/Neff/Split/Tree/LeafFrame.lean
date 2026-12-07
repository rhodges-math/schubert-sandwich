import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Record
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule

/-! # The leaf frame: zero tests of the coefficient words, the negated constant word, the record

On a node record the frame computes, side by side,
* `f1` = some bit of the real coefficient word `1` is set (address `0`),
* `f2` = some bit of a real coefficient word `j ≥ 2` is set (address `1`),
* the negation of the real coefficient word `0` (addresses `2 + k`),
* a copy of the record (addresses `2 + N + m`, `N` the negation frame's result count). -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The first output block of a parallel pair is the first schedule's result. -/
theorem LayerSchedule.parallelPair_left_contents (a b : LayerSchedule) (h : b.literalCount
    = a.literalCount)
    (input : Fin a.literalCount → Bool) {i : ℕ} (hi : i < a.resultCount) :
    (a.parallelPair b).contents input (a.parallelPair b).depth i = a.contents input a.depth i := by
  have e := LayerSchedule.parallelPair_left h input ⟨i, hi⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at e
  exact e

/-- The second output block of a parallel pair is the second schedule's result. -/
theorem LayerSchedule.parallelPair_right_contents (a b : LayerSchedule) (h : b.literalCount
    = a.literalCount)
    (input : Fin a.literalCount → Bool) {i : ℕ} (hi : i < b.resultCount) :
    (a.parallelPair b).contents input (a.parallelPair b).depth (a.resultCount + i) =
      b.contents (input ∘ Fin.cast h) b.depth i := by
  have e := LayerSchedule.parallelPair_right h input ⟨i, hi⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at e
  exact e

/-- Read the real coefficient word `1`. -/
def leafCoeffOneRoute (q wire : ℕ) : AddressedGate := .copy (2 ^ q + wire)

/-- Read the real coefficient words `2, 3, …`. -/
def leafHighRoute (q wire : ℕ) : AddressedGate :=
  if 2 * 2 ^ q ≤ wire then .copy wire else .constant false

/-- Test the linear coefficient word of a prospective leaf. -/
abbrev leafCoeffOneArm (q : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).routeInto (balancedDisjunction q)
    (leafCoeffOneRoute q)

/-- Test whether any coefficient above degree one is nonzero. -/
abbrev leafHighArm (q : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).routeInto (balancedDisjunction (2 * q))
    (leafHighRoute q)

/-- Negate the constant numerator word for the linear root formula. -/
abbrev leafNegArm (q : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).routeInto (signedNegationFrame q) AddressedGate.copy

/-- The negated constant word beside the record. -/
abbrev leafLowPair (q : ℕ) : LayerSchedule :=
  (leafNegArm q).parallelPair (bitSource (scaledPolynomialRecordWidth q))

/-- The high-coefficient test beside the last two arms. -/
abbrev leafRest (q : ℕ) : LayerSchedule := (leafHighArm q).parallelPair (leafLowPair q)

/-- The four arms on the common node record. -/
abbrev leafFrame (q : ℕ) : LayerSchedule := (leafCoeffOneArm q).parallelPair (leafRest q)

/-- Result count of the negation arm. -/
abbrev leafNegCount (q : ℕ) : ℕ := (signedNegationFrame q).resultCount

section Frame

variable {q n B : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]}

private theorem bitSource_read {W : ℕ} (input : Fin W → Bool) {i : ℕ} (hi : i < W) :
    (bitSource W).contents input 0 i = input ⟨i, hi⟩ :=
  bitSource_contents input ⟨i, hi⟩

/-- The first leaf flag records whether the linear coefficient is nonzero. -/
theorem leafFrame_f1 (hq : 0 < q) (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P) :
    (leafFrame q).contents (scaledPolynomialRecordBits rec) (leafFrame q).depth 0 =
      decide (P.coeff 1 ≠ 0) := by
  refine (LayerSchedule.parallelPair_left_contents (leafCoeffOneArm q) (leafRest q) rfl
    (scaledPolynomialRecordBits rec) (i := 0) Nat.one_pos).trans ?_
  rw [LayerSchedule.routeInto_contents, ← LayerSchedule.eval_eq_contents (balancedDisjunction q) _
    ⟨0, Nat.one_pos⟩]
  rw [show (⟨0, Nat.one_pos⟩ : Fin (balancedDisjunction q).resultCount) = 0 from rfl,
    balancedDisjunction_eval]
  congr 1
  rw [← h.exists_bit_iff hB 1]
  apply propext
  apply exists_congr
  intro k
  have h1 : (1 : ℕ) < 2 ^ q := Nat.one_lt_two_pow hq.ne'
  have e := scaledPolynomialRecordBits_real (q := q) rec ⟨1, h1⟩ k
  simp only [one_mul] at e
  change (bitSource _).contents _ 0 (2 ^ q + k.val) = true ↔ _
  rw [bitSource_read _ (by
    simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity]
    have := k.isLt
    nlinarith [Nat.one_le_two_pow (n := q)])]
  rw [e]

open Classical in
/-- The second leaf flag records whether a higher coefficient is nonzero. -/
theorem leafFrame_f2 (hn : n < 2 ^ q) (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P) :
    (leafFrame q).contents (scaledPolynomialRecordBits rec) (leafFrame q).depth 1 =
      decide (∃ j, 2 ≤ j ∧ P.coeff j ≠ 0) := by
  let bits : Fin (scaledPolynomialRecordWidth q) → Bool := scaledPolynomialRecordBits rec
  refine (LayerSchedule.parallelPair_right_contents (leafCoeffOneArm q) (leafRest q) rfl
    bits (i := 0) (by change 0 < 1 + _; omega)).trans ?_
  refine (LayerSchedule.parallelPair_left_contents (leafHighArm q) (leafLowPair q) rfl
    (bits ∘ Fin.cast rfl) (i := 0) Nat.one_pos).trans ?_
  rw [LayerSchedule.routeInto_contents,
    ← LayerSchedule.eval_eq_contents (balancedDisjunction (2 * q)) _ ⟨0, Nat.one_pos⟩,
    show (⟨0, Nat.one_pos⟩ : Fin (balancedDisjunction (2 * q)).resultCount) = 0 from rfl,
    balancedDisjunction_eval]
  congr 1
  apply propext
  have hsq : 2 ^ (2 * q) = 2 ^ q * 2 ^ q := by rw [two_mul, pow_add]
  have hW : 2 ^ q * 2 ^ q ≤ scaledPolynomialRecordWidth q := by
    simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity]
    omega
  constructor
  · rintro ⟨k, hk⟩
    change (leafHighRoute q k.val).eval _ = true at hk
    unfold leafHighRoute at hk
    split at hk
    · rename_i hlo
      have hk' : k.val < 2 ^ q * 2 ^ q := hsq ▸ k.isLt
      have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
      let j : Fin (2 ^ q) := ⟨k.val / 2 ^ q, (Nat.div_lt_iff_lt_mul hpos).mpr hk'⟩
      let b : Fin (2 ^ q) := ⟨k.val % 2 ^ q, Nat.mod_lt _ hpos⟩
      have hkjb : j.val * 2 ^ q + b.val = k.val := by
        simp only [j, b]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      have hj2 : 2 ≤ j.val := by
        simp only [j]
        exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      refine ⟨j.val, hj2, (h.exists_bit_iff hB j.val).mp ⟨b, ?_⟩⟩
      rw [← scaledPolynomialRecordBits_real]
      rw [AddressedGate.eval, bitSource_read _ (by omega)] at hk
      refine (congrArg _ (Fin.ext ?_)).trans hk
      exact hkjb
    · exact absurd hk (by simp [AddressedGate.eval])
  · rintro ⟨j, hj2, hj⟩
    have hjn : j ≤ n := (Polynomial.le_natDegree_of_ne_zero hj).trans h.natDegree_le'
    have hjq : j < 2 ^ q := by omega
    obtain ⟨b, hb⟩ := (h.exists_bit_iff hB j).mpr hj
    have hlt : j * 2 ^ q + b.val < 2 ^ (2 * q) := by
      rw [hsq]
      have := block_address_lt (⟨j, hjq⟩ : Fin (2 ^ q)) b
      exact this
    refine ⟨⟨j * 2 ^ q + b.val, hlt⟩, ?_⟩
    change (leafHighRoute q (j * 2 ^ q + b.val)).eval _ = true
    unfold leafHighRoute
    rw [ite_eq_left (by nlinarith), AddressedGate.eval, bitSource_read _ (by omega)]
    have e := scaledPolynomialRecordBits_real (q := q) rec ⟨j, hjq⟩ b
    exact e.trans hb

/-- The negation block reserves space for a full modular word. -/
theorem leafNegCount_ge (q : ℕ) : 2 ^ q ≤ leafNegCount q := by
  have h : 2 ^ q ≤ (wordSubtractSchedule q).width + 2 ^ q := Nat.le_add_left _ _
  exact h

/-- The negation block contains the negated real constant coefficient. -/
theorem leafFrame_neg (k : Fin (2 ^ q)) :
    (leafFrame q).contents (scaledPolynomialRecordBits rec) (leafFrame q).depth (2 + k.val) =
      modularBit (-(((rec.numerator.coeff 0).re : ℤ) : ZMod (2 ^ (2 ^ q)))) k := by
  let bits : Fin (scaledPolynomialRecordWidth q) → Bool := scaledPolynomialRecordBits rec
  have hN : k.val < leafNegCount q := k.isLt.trans_le (leafNegCount_ge q)
  rw [show 2 + k.val = 1 + (1 + k.val) by omega]
  refine (LayerSchedule.parallelPair_right_contents (leafCoeffOneArm q) (leafRest q) rfl
    bits (i := 1 + k.val)
    (by change 1 + k.val < 1 + (leafNegCount q + scaledPolynomialRecordWidth q); omega)).trans ?_
  refine (LayerSchedule.parallelPair_right_contents (leafHighArm q) (leafLowPair q) rfl
    (bits ∘ Fin.cast rfl) (i := k.val)
    (by change k.val < leafNegCount q + scaledPolynomialRecordWidth q; omega)).trans ?_
  refine (LayerSchedule.parallelPair_left_contents (leafNegArm q)
    (bitSource (scaledPolynomialRecordWidth q)) rfl
    ((bits ∘ Fin.cast rfl) ∘ Fin.cast rfl) (i := k.val) hN).trans ?_
  rw [LayerSchedule.routeInto_contents]
  convert (signedNegationFrame_contents (q := q) (((rec.numerator.coeff 0).re : ℤ) : ZMod _) k).1
    using 2
  funext i
  have hiW : i.val < scaledPolynomialRecordWidth q := by
    have hi : i.val < 2 ^ q := i.isLt
    simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity]
    nlinarith [Nat.one_le_two_pow (n := q)]
  have e := scaledPolynomialRecordBits_real (q := q) rec ⟨0, Nat.two_pow_pos q⟩ i
  simp only [zero_mul, zero_add] at e
  exact (bitSource_read _ hiW).trans e

/-- The leaf frame retains the scaled polynomial record after the tests. -/
theorem leafFrame_record (m : Fin (scaledPolynomialRecordWidth q)) :
    (leafFrame q).contents (scaledPolynomialRecordBits rec) (leafFrame q).depth
      (2 + leafNegCount q + m.val) = scaledPolynomialRecordBits rec m := by
  let bits : Fin (scaledPolynomialRecordWidth q) → Bool := scaledPolynomialRecordBits rec
  rw [show 2 + leafNegCount q + m.val = 1 + (1 + (leafNegCount q + m.val)) by omega]
  refine (LayerSchedule.parallelPair_right_contents (leafCoeffOneArm q) (leafRest q) rfl
    bits (i := 1 + (leafNegCount q + m.val))
    (by change 1 + (leafNegCount q + m.val) < 1 + (leafNegCount q + scaledPolynomialRecordWidth q)
        have := m.isLt; omega)).trans ?_
  refine (LayerSchedule.parallelPair_right_contents (leafHighArm q) (leafLowPair q) rfl
    (bits ∘ Fin.cast rfl) (i := leafNegCount q + m.val)
    (by change leafNegCount q + m.val < leafNegCount q + scaledPolynomialRecordWidth q
        have := m.isLt; omega)).trans ?_
  refine (LayerSchedule.parallelPair_right_contents (leafNegArm q)
    (bitSource (scaledPolynomialRecordWidth q)) rfl
    ((bits ∘ Fin.cast rfl) ∘ Fin.cast rfl) (i := m.val) m.isLt).trans ?_
  exact bitSource_contents _ m

end Frame

end RelativizedClasses
