import SchubertSandwich.RealAlgebraicSets.Elimination.BlockDegreeOutput
import SchubertSandwich.PolynomialSystems.Elimination.InputCoefficientMagnitude
import SchubertSandwich.RealAlgebraicSets.Elimination.OutputAtomBounds
import SchubertSandwich.PolynomialSystems.Elimination.FinalOutputResource

/-! # One-free-variable elimination with degree, count and coefficient bounds -/

namespace PolynomialSystems

open WithinExponent

private theorem le_pow_of_one_le (s a : ℕ) (hs : 0 < s) (ha : 1 ≤ a) : s ≤ s ^ a := by
  calc
    s = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ a := Nat.pow_le_pow_right hs ha

private theorem blockCount_times_cap {s k K p : ℕ} (hs : 3 ≤ s) (hk : k ≤ K) :
    k * (s ^ p + 1) ≤ s ^ (p + K + 1) := by
  have hK : K ≤ s ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hP : 1 ≤ s ^ p := Nat.one_le_of_lt (Nat.pow_pos (by omega))
  have h : s ^ p + 1 ≤ s ^ (p + 1) := by
    rw [pow_succ]
    calc
      _ ≤ s ^ p + s ^ p := Nat.add_le_add_left hP _
      _ = s ^ p * 2 := (Nat.mul_two _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ s ^ K * s ^ (p + 1) := Nat.mul_le_mul (hk.trans hK) h
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Renegar's elimination yields a finite integer DNF with uniformly bounded
counts, degrees, and binary coefficient widths. -/
theorem renegarQuantifierElimination : RenegarQuantifierElimination := by
  intro K
  let p := 1 + 8 * (K + 1)
  let power := p + K + 5
  refine ⟨power, ?_⟩
  intro input degree width hBlocks hFit
  let s := input.geometrySize degree + 2
  let k := input.blocks.length
  let E := s ^ p
  let U := s ^ (p + K + 1)
  let W := width + s * s
  let L := s ^ (1 + 8 * k)
  let S := BlockState.ofFormula input
  have hs : 3 ≤ s := by dsimp [s, RealQEFormula.geometrySize]; omega
  have hs₀ : 0 < s := by omega
  have hInput : quantifiedVariableCount input.blocks + 2 ≤ s ∧ input.atomCount ≤ s ∧ degree ≤ s :=
    by
    dsimp [s, RealQEFormula.geometrySize]
    omega
  have hTests : WithinExponent (s ^ 1) S.tests := by
    rw [pow_one]
    exact (self s).narrow hInput.2.1
  have hDegree : WithinExponent (s ^ 1) degree := by rw [pow_one]; exact (self s).narrow hInput.2.2
  have hWeight : S.FitsWeight W := input.input_weight_le degree width s le_rfl hFit
  have hE (j : ℕ) (hj : j ≤ k) : 64 * samplingDimensionExponent s (s ^ (1 + 8 * j) + 2) ≤ E := by
    refine (projectionExponent_le hs (by omega)).trans (Nat.pow_le_pow_right hs₀ ?_)
    have hJ : j ≤ K := hj.trans hBlocks
    dsimp only [p]
    omega
  obtain ⟨T, D, hT, hD, hD', hWT, hMeaning⟩ :=
    BlockState.exists_eliminatePrefix input.blocks s hs E hInput.1 S degree 1 W le_rfl
      hTests hDegree hFit.1 hWeight hE
  obtain ⟨out, hTruth, hClauses, hAtoms, hSource⟩ := T.exists_output D hD'
  have hLE : L ≤ E := Nat.pow_le_pow_right hs₀ (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (hBlocks.trans (Nat.le_succ _))) _)
  have hEU : E ≤ U := Nat.pow_le_pow_right hs₀ (by omega)
  have hU : 3 ≤ U := hs.trans (le_pow_of_one_le s _ hs₀ (by omega))
  have hUsq : s * s + 1 ≤ U := by
    have h := Nat.mul_pos hs₀ hs₀
    calc
      _ ≤ s * s + s * s := Nat.add_le_add_left h _
      _ = 2 * (s * s) := (Nat.two_mul _).symm
      _ ≤ s * (s * s) := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hs₀ (by dsimp [p]; omega)
  have hKTimes : k * (E + 1) ≤ U := blockCount_times_cap hs hBlocks
  have hBudget : 8 * U ≤ s ^ power := by
    have ht : 8 ≤ s ^ 4 := (by decide : 8 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hs _)
    calc
      _ ≤ s ^ 4 * U := Nat.mul_le_mul_right _ ht
      _ = _ := by dsimp only [U, power]; rw [← pow_add]; congr 1; omega
  obtain ⟨hOut, hFlat⟩ := outputSlotBounds hT hD (hLE.trans hEU) hU
  refine ⟨out, fun x => (hTruth x).trans (Iff.of_eq (hMeaning x)),
    hClauses.trans (hOut.mono hBudget), hAtoms.trans (hFlat.mono hBudget), ?_⟩
  intro atom ha
  obtain ⟨i, j, hAtom⟩ := hSource atom ha
  let V := (W + 1) * 2 ^ (k * (E + 1))
  have hDer := freeDerivative_atomBounds (T.polynomial i) D V j (hD' i) (hWT i)
  dsimp only at hDer
  rw [hAtom]
  have hUCap : U ≤ s ^ power :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (8 : ℕ))).trans hBudget
  have hDegreeCap : D ≤ 2 ^ (s ^ power) := hD.mono ((hLE.trans hEU).trans hUCap)
  refine ⟨hDer.1.trans hDegreeCap, fun l => ?_⟩
  have hWidth := coefficientOutputWidth_le (I := width) hD (hLE.trans hEU) hU hUsq hKTimes
  exact (hDer.2 l).trans (hWidth.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    hBudget)))

end PolynomialSystems
