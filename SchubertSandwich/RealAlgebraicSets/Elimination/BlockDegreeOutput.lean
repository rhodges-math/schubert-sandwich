import SchubertSandwich.RealAlgebraicSets.Elimination.BlockCoefficientWidth
import SchubertSandwich.PolynomialSystems.Elimination.SplitBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionResourceBounds

/-! # The fixed-block bounds on the number and degrees of output tests -/

namespace PolynomialSystems

open MvPolynomial WithinExponent

/-- Eliminating the last block bounds both the new count and the new degrees. -/
theorem BlockState.eliminateLast_degree_le {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) (B : ℕ)
    (hB : ∀ i, (S.polynomial i).totalDegree ≤ B) (i : Fin (S.eliminateLast d hd he hG).tests) :
    ((S.eliminateLast d hd he hG).polynomial i).totalDegree ≤ samplingProjectionBaseDegree block.2
      d B := by
  let e := prefixBlockEquiv blocks block
  let a := (samplingProjectionOrdinal S.tests block.2 d).index.symm i
  let D := mvTotalDegreeMeasure (Fin (quantifiedVariableCount blocks + 1)) ℤ
  exact samplingProjectionTest_baseDegree_le D (fun j => splitBlockPolynomial e (S.polynomial j))
    a.1 B
    (fun j => (splitBlockPolynomial_baseDegree_le _ _).trans (hB j)) a.2

/-- The dimension-dependent projection exponent fits a fixed power of the base. -/
theorem projectionExponent_le {s a : ℕ} (hs : 3 ≤ s) (ha : 1 ≤ a) :
    64 * samplingDimensionExponent s (s ^ a + 2) ≤ s ^ (a + 8) := by
  have hL : s ≤ s ^ a := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ a := Nat.pow_le_pow_right (by omega) ha
  have hInner : 2 * s + (s ^ a + 2) + 4 ≤ 5 * s ^ a := by omega
  have hSize : s + 1 ≤ 2 * s := by omega
  have hConstant : 640 ≤ s ^ 7 := (by decide : 640 ≤ 3 ^ 7).trans (Nat.pow_le_pow_left hs 7)
  calc
    _ ≤ 64 * ((5 * s ^ a) * (2 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hInner hSize)
    _ = (640 : ℕ) * s * s ^ a := by ring
    _ ≤ s ^ 7 * s * s ^ a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hConstant)
    _ = _ := by rw [← pow_succ, ← pow_add, Nat.add_comm]

private theorem coefficientWidth_succ_le (W E : ℕ) :
    (W + 1) * 2 ^ E + 1 ≤ (W + 1) * 2 ^ (E + 1) := by
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
  have h : 1 ≤ (W + 1) * 2 ^ E :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  omega

/-- A fixed sequence of projections gives singly exponential test and degree
bounds, with coefficient width linear in its original width. -/
theorem BlockState.exists_eliminatePrefix (blocks : List RealBlock) (s : ℕ) (hs : 3 ≤ s) (E : ℕ)
    (hSize : quantifiedVariableCount blocks + 2 ≤ s) (S : BlockState blocks)
    (B a W : ℕ) (ha : 1 ≤ a) (hTests : WithinExponent (s ^ a) S.tests)
    (hDegree : WithinExponent (s ^ a) B) (hB : ∀ i, (S.polynomial i).totalDegree ≤ B)
    (hW : S.FitsWeight W)
    (hCap : ∀ j ≤ blocks.length, 64 * samplingDimensionExponent s (s ^ (a + 8 * j) + 2) ≤ E) :
    ∃ (T : BlockState []) (D : ℕ),
      WithinExponent (s ^ (a + 8 * blocks.length)) T.tests ∧
      WithinExponent (s ^ (a + 8 * blocks.length)) D ∧
      (∀ i, (T.polynomial i).totalDegree ≤ D) ∧
      T.FitsWeight ((W + 1) * 2 ^ (blocks.length * (E + 1))) ∧
      ∀ x, T.truth (fun _ => x) = quantifyRealBlocks blocks S.truth x := by
  revert hSize S B a W
  induction blocks using List.reverseRecOn with
  | nil =>
    intro _ S B a W _ hTests hDegree hB hW _
    have hW' : S.FitsWeight (W + 1) := fun i => (hW i).mono (Nat.le_succ _)
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, pow_zero, Nat.mul_one]
    exact ⟨S, B, hTests, hDegree, hB, hW', fun _ => rfl⟩
  | append_singleton blocks block ih =>
    intro hSize S B a W ha hTests hDegree hB hW hCap
    rw [quantifiedVariableCount_snoc] at hSize
    let d := 2 * (B + 1)
    have hd : 1 < d := by dsimp [d]; omega
    have he : Even d := ⟨B + 1, Nat.two_mul _⟩
    have hG (i) : (S.polynomial i).totalDegree ≤ d - 1 := (hB i).trans (by dsimp [d]; omega)
    let U := S.eliminateLast d hd he hG
    let D := samplingProjectionBaseDegree block.2 d B
    let W' := (W + 1) * 2 ^ E
    have hD (i) : (U.polynomial i).totalDegree ≤ D := S.eliminateLast_degree_le d hd he hG B hB i
    have hExpD : WithinExponent (s ^ a + 2) d := by
      have h := (show WithinExponent 1 2 by decide).mul hDegree.succ
      exact h.mono (by omega)
    have hExpM : WithinExponent (s ^ a + 2) S.tests := hTests.mono (Nat.le_add_right _ _)
    have hn : block.2 + 2 ≤ s := by omega
    obtain ⟨hU, hD'⟩ := samplingProjection_resourceBounds (t := s) hn hExpM hExpD
      (hDegree.mono (Nat.le_add_right _ _))
    have hCapSize : 24 * samplingDimensionExponent s (s ^ a + 2) ≤ s ^ (a + 8) :=
      (Nat.mul_le_mul_right _ (by decide : 24 ≤ 64)).trans (projectionExponent_le hs ha)
    have hCapHere : 64 * samplingDimensionExponent s (s ^ a + 2) ≤ E := by
      simpa only [Nat.mul_zero, Nat.add_zero] using hCap 0 (Nat.zero_le _)
    have hW' : U.FitsWeight W' := fun i => (S.eliminateLast_fitsWeight d hd he hG hn hExpM hExpD
      hW i).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hCapHere))
    have hCapRest (j : ℕ) (hj : j ≤ blocks.length) :
        64 * samplingDimensionExponent s (s ^ (a + 8 + 8 * j) + 2) ≤ E := by
      have hj' : j + 1 ≤ (blocks ++ [block]).length := by simpa using Nat.add_le_add_right hj 1
      rw [show a + 8 + 8 * j = a + 8 * (j + 1) by omega]
      exact hCap (j + 1) hj'
    obtain ⟨T, F, hT, hF, hF', hWT, hS⟩ := ih (by omega) U D (a + 8) W' (by omega)
      (hU.mono hCapSize) (hD'.mono hCapSize) hD hW' hCapRest
    have hLen : a + 8 + 8 * blocks.length = a + 8 * (blocks ++ [block]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hWFinal : (W' + 1) * 2 ^ (blocks.length * (E + 1)) ≤ (W + 1) * 2 ^ ((blocks ++
      [block]).length * (E + 1)) := by
      apply (Nat.mul_le_mul_right _ (coefficientWidth_succ_le W E)).trans
      rw [Nat.mul_assoc, ← pow_add, List.length_append, List.length_singleton,
        Nat.add_mul blocks.length 1 (E + 1), one_mul, Nat.add_comm (E + 1)]
    exact ⟨T, F, hLen ▸ hT, hLen ▸ hF, hF', fun i => (hWT i).mono hWFinal,
      fun x => (hS x).trans (S.eliminateLast_holds d hd he hG x)⟩

end PolynomialSystems
