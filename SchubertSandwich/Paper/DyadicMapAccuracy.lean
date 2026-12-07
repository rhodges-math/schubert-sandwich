import SchubertSandwich.Paper.DyadicPointAccuracy
import SchubertSandwich.Paper.DyadicMapPrograms
import SchubertSandwich.Paper.RationalCoefficientAssembly
import SchubertSandwich.CompactIncidence.SchubertJetFormulas

/-!
# Scalar accuracy of the coordinate and marker jet programs

The same all-order matrix entry errors pass through the canonical target projection and
the affine trace formula. The target error is unchanged, and the marker error gains `4n`.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming CompactIncidence RationalRotations DyadicEvaluation
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputDimension inputPermutation inputWords inputWordLength
  inputWordLabel inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength
  firstWordQuery streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

section Point

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
  (exponent accuracy : ℕ) (p : Fin (coordinateDimension (inputDimension z)) → ℤ)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "point" => DataEncode.bitstringEncode (List.ofFn p)
local notation "L" => dyadicPointBitBudget exponent point
local notation "x" => (fun k : Fin d => (p k : ℝ) / (2 : ℝ) ^ exponent)
local notation "dirs" => (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
local notation "W" => schubertIncidence (inputPermutation 0 z hz) (inputPermutation 1 z hz)
  (inputPermutation 2 z hz) (Iff.mp (inputIsBalanced_iff z hz) hb)
local notation "F" => schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
  (inputPermutation 2 z hz) (Iff.mp (inputIsBalanced_iff z hz) hb)
local notation "P" => schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
  (inputPermutation 2 z hz) (Iff.mp (inputIsBalanced_iff z hz) hb)
local notation "ε" => ((2 : ℝ) ^ accuracy)⁻¹

/-- The scalar numerator approximates the corresponding entry of the full matrix jet. -/
theorem dyadicPointEntryNumerator_jet_error (imag third : Bool) (order : Fin 3)
    (u v : Fin d) (i j : Fin n) :
    |(((dyadicPointEntryNumerator imag third z exponent accuracy L point
        (finiteJetComponentCode d order u v) i.val j.val : ℚ) /
          (2 : ℚ) ^ (accuracy + 1) : ℚ) : ℝ) -
      (if imag then
        ((if third then (jetComponent (secondJet dirs W x) order u v).2 else
          (jetComponent (secondJet dirs W x) order u v).1) i j).im
      else ((if third then (jetComponent (secondJet dirs W x) order u v).2 else
        (jetComponent (secondJet dirs W x) order u v).1) i j).re)| ≤ ε := by
  have hw := dyadicPointEntryWords_error imag third z hz hb exponent accuracy p order u v i j
  dsimp only at hw
  rw [dyadicPointEntryWords_value imag third z exponent accuracy L point
    (finiteJetComponentCode d order u v) i.val j.val (Nat.le_max_left _ _)] at hw
  have he := jetComponent_schubertIncidence_entry
    (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation 2 z hz)
    ((inputIsBalanced_iff z hz).mp hb) dirs x third i j order u v
  have heq := congrArg (fun q : ℂ =>
    |(((dyadicPointEntryNumerator imag third z exponent accuracy L point
      (finiteJetComponentCode d order u v) i.val j.val : ℚ) /
        (2 : ℚ) ^ (accuracy + 1) : ℚ) : ℝ) - if imag then q.im else q.re|) he
  exact (congrArg (fun r : ℝ => r ≤ ε) heq).mp hw.le

private theorem matrix_errors (order : Fin 3) (u v : Fin d) :
    (∀ (b : Fin 2) (i j : Fin n),
      |(((dyadicPointEntryNumerator false (decide (b.val ≠ 0)) z exponent accuracy L point
          (finiteJetComponentCode d order u v) i.val j.val : ℚ) /
            (2 : ℚ) ^ (accuracy + 1) : ℚ) : ℝ) -
        ((if b = 0 then (jetComponent (secondJet dirs W x) order u v).1 else
          (jetComponent (secondJet dirs W x) order u v).2) i j).re| ≤ ε) ∧
    (∀ (b : Fin 2) (i j : Fin n),
      |(((dyadicPointEntryNumerator true (decide (b.val ≠ 0)) z exponent accuracy L point
          (finiteJetComponentCode d order u v) i.val j.val : ℚ) /
            (2 : ℚ) ^ (accuracy + 1) : ℚ) : ℝ) -
        ((if b = 0 then (jetComponent (secondJet dirs W x) order u v).1 else
          (jetComponent (secondJet dirs W x) order u v).2) i j).im| ≤ ε) := by
  constructor
  · intro b i j
    fin_cases b
    · exact dyadicPointEntryNumerator_jet_error
        z hz hb exponent accuracy p false false order u v i j
    · exact dyadicPointEntryNumerator_jet_error z hz hb exponent accuracy p false true order u v i j
  · intro b i j
    fin_cases b
    · exact dyadicPointEntryNumerator_jet_error z hz hb exponent accuracy p true false order u v i j
    · exact dyadicPointEntryNumerator_jet_error z hz hb exponent accuracy p true true order u v i j

/-- Every coordinate-map value or derivative word has the unchanged scalar entry error. -/
theorem dyadicCoordinateWords_error (order : Fin 3) (u v row : Fin d) :
    |(rationalWordValue (dyadicMapWorkingWidth z accuracy L)
        (dyadicCoordinateWords z exponent accuracy L point
          (finiteJetComponentCode d order u v) row.val) : ℝ) -
      jetComponent (secondJet dirs F x) order u v row| ≤ ε := by
  let c := finiteJetComponentCode d order u v
  let re : Fin 2 → Matrix (Fin n) (Fin n) ℚ := fun b i j =>
    (dyadicPointEntryNumerator false (decide (b.val ≠ 0)) z exponent accuracy L point c
      i.val j.val : ℚ) / (2 : ℚ) ^ (accuracy + 1)
  let im : Fin 2 → Matrix (Fin n) (Fin n) ℚ := fun b i j =>
    (dyadicPointEntryNumerator true (decide (b.val ≠ 0)) z exponent accuracy L point c
      i.val j.val : ℚ) / (2 : ℚ) ^ (accuracy + 1)
  let G := jetComponent (secondJet dirs W x) order u v
  have hentries := matrix_errors z hz hb exponent accuracy p order u v
  have hnorm := rationalTargetCoords_error G re im ε (by positivity) hentries.1 hentries.2
  have hcoord : |(rationalTargetCoords re im row : ℝ) - targetCoords G row| ≤ ε :=
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε)).mp hnorm row
  have hpow : (2 : ℚ) ^ (accuracy + 2) = 2 * (2 : ℚ) ^ (accuracy + 1) := by
    rw [show accuracy + 2 = (accuracy + 1) + 1 by omega, pow_succ]
    ring
  have hword : rationalWordValue (dyadicMapWorkingWidth z accuracy L)
      (dyadicCoordinateWords z exponent accuracy L point c row.val) =
        rationalTargetCoords re im row := by
    have hv := dyadicCoordinateWords_value z exponent accuracy L point c row.val
      (Nat.le_max_left _ _)
    rw [hpow] at hv
    exact hv.trans (integerTargetNumerator_quotient
      (fun third => dyadicPointEntryNumerator false third z exponent accuracy L point c)
      (fun third => dyadicPointEntryNumerator true third z exponent accuracy L point c)
      ((2 : ℚ) ^ (accuracy + 1)) (by positivity) row)
  have htrue := congrArg (fun f : Fin d → ℝ => f row)
    (jetComponent_schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb) dirs x order u v)
  have heq := congrArg₂ (fun a b : ℝ => |a - b|)
    (congrArg (fun q : ℚ => (q : ℝ)) hword) htrue
  exact heq.symm ▸ hcoord

/-- Every marker value or derivative word gains at most the stated `4n` trace error. -/
theorem dyadicMarkerWords_error (order : Fin 3) (u v : Fin d) :
    |(rationalWordValue (dyadicMapWorkingWidth z accuracy L)
        (dyadicMarkerWords z exponent accuracy L point (finiteJetComponentCode d order u v)) : ℝ) -
      jetComponent (secondJet dirs P x) order u v| ≤ 4 * n * ε := by
  let c := finiteJetComponentCode d order u v
  let Cq : ℚ := if c = 0 then 4 * n else 0
  let re : Fin 2 → Matrix (Fin n) (Fin n) ℚ := fun b i j =>
    (dyadicPointEntryNumerator false (decide (b.val ≠ 0)) z exponent accuracy L point c
      i.val j.val : ℚ) / (2 : ℚ) ^ (accuracy + 1)
  let G := jetComponent (secondJet dirs W x) order u v
  have hre := (matrix_errors z hz hb exponent accuracy p order u v).1
  have hbound := rationalTraceCombination_error Cq G re ε hre
  have hword : rationalWordValue (dyadicMapWorkingWidth z accuracy L)
      (dyadicMarkerWords z exponent accuracy L point c) =
        Cq - 2 * ∑ i, re 0 i i - 2 * ∑ i, re 1 i i := by
    have hv := dyadicMarkerWords_value z exponent accuracy L point c (Nat.le_max_left _ _)
    exact hv.trans (integerTraceJetNumerator_quotient n accuracy c
      (fun third => dyadicPointEntryNumerator false third z exponent accuracy L point c))
  have hC : (Cq : ℝ) = if order.val = 0 then (4 * n : ℝ) else 0 := by
    by_cases ho : order.val = 0
    · have hc : c = 0 := (finiteJetComponentCode_eq_zero_iff d order u v).mpr ho
      simp only [Cq, hc, ho, ite_true, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    · have hc : c ≠ 0 := (finiteJetComponentCode_eq_zero_iff d order u v).not.mpr ho
      simp only [Cq, hc, ho, ite_false, Rat.cast_zero]
  have htrue : jetComponent (secondJet dirs P x) order u v =
      (Cq : ℝ) - 2 * realTraceCLM G.1 - 2 * realTraceCLM G.2 := by
    rw [hC]
    exact jetComponent_schubertBranchMarker (inputPermutation 0 z hz)
      (inputPermutation 1 z hz) (inputPermutation 2 z hz)
      ((inputIsBalanced_iff z hz).mp hb) dirs x order u v
  have heq := congrArg₂ (fun a b : ℝ => |a - b|)
    (congrArg (fun q : ℚ => (q : ℝ)) hword) htrue
  exact heq.symm ▸ hbound

/-- The marker value error needs no source index, so it includes zero-dimensional inputs. -/
theorem dyadicMarkerWords_value_error :
    |(rationalWordValue (dyadicMapWorkingWidth z accuracy L)
        (dyadicMarkerWords z exponent accuracy L point 0) : ℝ) - P x| ≤ 4 * n * ε := by
  let re : Fin 2 → Matrix (Fin n) (Fin n) ℚ := fun b i j =>
    (dyadicPointEntryNumerator false (decide (b.val ≠ 0)) z exponent accuracy L point 0
      i.val j.val : ℚ) / (2 : ℚ) ^ (accuracy + 1)
  have hre : ∀ (b : Fin 2) (i j : Fin n),
      |(re b i j : ℝ) - ((if b = 0 then (W x).1 else (W x).2) i j).re| ≤ ε := by
    intro b i j
    have hn : 0 < n := by have hi := i.isLt; omega
    have hd : 0 < d := by change 0 < 2 * (n * n); positivity
    let k : Fin d := ⟨0, hd⟩
    exact (matrix_errors z hz hb exponent accuracy p 0 k k).1 b i j
  have hbound := rationalTraceMarker_error (W x) re ε hre
  have hword : rationalWordValue (dyadicMapWorkingWidth z accuracy L)
      (dyadicMarkerWords z exponent accuracy L point 0) = rationalTraceMarker re := by
    have hv := dyadicMarkerWords_value z exponent accuracy L point 0 (Nat.le_max_left _ _)
    exact hv.trans (integerTraceMarkerNumerator_quotient n accuracy
      (fun third => dyadicPointEntryNumerator false third z exponent accuracy L point 0))
  have htrue : P x = matrixTraceMarker (W x) := by
    simpa only [matrixTraceMarker, realTraceCLM_apply] using
      schubertBranchMarker_eq_realTrace (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb) x
  have heq := congrArg₂ (fun a b : ℝ => |a - b|)
    (congrArg (fun q : ℚ => (q : ℝ)) hword) htrue
  exact heq.symm ▸ hbound

end Point

end Sandwich
