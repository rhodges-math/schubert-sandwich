import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketPrimalSpec

/-! # Polynomial size and validity of the decoded chart arithmetic -/

noncomputable section

namespace Sandwich

open Encodings

attribute [local irreducible] inputDimension inputPermutation inputWordLength chartFactorCircuit
  chartWordIdentityCircuit

/-- The decoded word uses only short constants and valid denominators. -/
theorem chartPacketWordCircuit_valid (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (word : Fin 3) :
    (chartPacketWordCircuit z hz balanced c word).wires.program.Valid Set.univ 4 := by
  let base := chartWordIdentityCircuit c.Free (inputDimension z)
  let factors := List.ofFn (chartFactorCircuit z hz balanced c word)
  have valid : ∀ F ∈ factors, F.wires.program.Valid Set.univ 4 := by
    intro F hF
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact chartFactorCircuit_valid z hz balanced c word i
  unfold chartPacketWordCircuit
  exact chartWordFold_valid base factors Set.univ (chartWordIdentityCircuit_valid c.Free
    (inputDimension z)) valid

/-- The decoded word's gate budget counts one bounded multiplication for every disk factor. -/
theorem chartPacketWordCircuit_size (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (word : Fin 3) :
    (chartPacketWordCircuit z hz balanced c word).wires.program.size ≤
      (inputDimension z * inputDimension z * 2) * chartWordGateBudget (inputDimension z)
        (inputWordLength word z) := by
  let n := inputDimension z
  let base := chartWordIdentityCircuit c.Free n
  let factors := List.ofFn (chartFactorCircuit z hz balanced c word)
  have bound : ∀ F ∈ factors, F.wires.program.size ≤ (n * n * 2) * 64 := by
    intro F hF
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact chartFactorCircuit_size_le z hz balanced c word i
  have h := chartWordFold_size_le base factors (chartWordIdentityCircuit_size c.Free n) bound
  unfold chartPacketWordCircuit
  simpa only [base, n, factors, List.length_ofFn] using h

/-- Diagonal terminal phases have total positive rational denominators. -/
theorem chartPacketPhaseCircuit_valid (z : List Bool) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) (side : Bool) :
    (chartPacketPhaseCircuit z hn c side).wires.program.Valid Set.univ 4 := by
  unfold chartPacketPhaseCircuit
  apply MatrixCircuit.ofExpressions_valid
  intro i j
  unfold orderedChartDiagonal
  split
  · exact chartPhaseExpr_valid c _ _ _
  · have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4 := by decide
    exact ⟨hz, hz⟩

/-- Each diagonal terminal phase uses at most twenty elementary gates per complex entry. -/
theorem chartPacketPhaseCircuit_size (z : List Bool) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) (side : Bool) :
    (chartPacketPhaseCircuit z hn c side).wires.program.size ≤ inputDimension z * inputDimension
      z * 2 * 20 := by
  unfold chartPacketPhaseCircuit
  apply MatrixCircuit.ofExpressions_size_le
  intro i j
  unfold orderedChartDiagonal
  split
  · obtain ⟨h₁, h₂⟩ := chartPhaseExpr_gates_le c _ (chartPacketTerminalPosition_angle _ hn side i)
    unfold ComplexWireExpr.gates
    omega
  · exact (by decide : 2 ≤ 20)

private theorem chartFrame_valid {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n) (row : Fin n → Fin n)
    (h : M.wires.program.Valid Set.univ 4) : (M.reindexRows row).wires.program.Valid Set.univ 4 := h

private theorem chartFrame_size {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n) (row : Fin n → Fin n) :
    (M.reindexRows row).wires.program.size = M.wires.program.size := rfl

attribute [local irreducible] chartPacketWordCircuit chartPacketPhaseCircuit MatrixCircuit.product

/-- The incidence products preserve the bounds on constants and denominators. -/
theorem chartPacketIncidenceCircuit_valid (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart (inputDimension z))
    (side : Bool) :
    (chartPacketIncidenceCircuit z hz balanced hn c side).wires.program.Valid Set.univ 4 := by
  let first := chartPacketFrameCircuit z hz balanced c
  let phase := chartPacketPhaseCircuit z hn c side
  let word := chartPacketWordCircuit z hz balanced c (if side then 2 else 1)
  have hf : first.wires.program.Valid Set.univ 4 := by
    unfold first chartPacketFrameCircuit
    exact chartFrame_valid _ _ (chartPacketWordCircuit_valid z hz balanced c 0)
  have hp : phase.wires.program.Valid Set.univ 4 := chartPacketPhaseCircuit_valid z hn c side
  have hw : word.adjoint.wires.program.Valid Set.univ 4 :=
    matrixAdjointOrdered_valid word.wires Set.univ (chartPacketWordCircuit_valid z hz balanced c
      (if side then 2 else 1))
  unfold chartPacketIncidenceCircuit
  exact MatrixCircuit.product_valid (first.product phase) word.adjoint Set.univ
    (MatrixCircuit.product_valid first phase Set.univ hf hp) hw

attribute [local irreducible] chartPacketIncidenceCircuit

/-- The typed decoded chart is valid on the full space of real coordinates. -/
theorem chartPacketTypedPrimal_valid (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart
      (inputDimension z)) :
    (chartPacketTypedPrimal z hz balanced hn c).program.Valid Set.univ 4 := by
  unfold chartPacketTypedPrimal
  exact orderedTargetWires_valid (chartPacketIncidenceCircuit z hz balanced hn c false).wires
    (chartPacketIncidenceCircuit z hz balanced hn c true).wires (chartPacketIncidenceCircuit_valid z
      hz balanced hn c false)
    (chartPacketIncidenceCircuit_valid z hz balanced hn c true)

private theorem chartPacketIncidenceCircuit_size_le (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart (inputDimension z))
    (side : Bool) :
    (chartPacketIncidenceCircuit z hz balanced hn c side).wires.program.size ≤
      (inputDimension z * inputDimension z * 2) *
        (26 + 2 * (8 * inputDimension z + 2) +
          (inputWordLength 0 z + inputWordLength (if side then 2 else 1) z) *
          (64 + (8 * inputDimension z + 2))) := by
  let n := inputDimension z
  let d := n * n * 2
  let first := chartPacketFrameCircuit z hz balanced c
  let phase := chartPacketPhaseCircuit z hn c side
  let j : Fin 3 := if side then 2 else 1
  let other := chartPacketWordCircuit z hz balanced c j
  have hf : first.wires.program.size ≤ d * chartWordGateBudget n (inputWordLength 0 z) := by
    unfold first chartPacketFrameCircuit
    rw [chartFrame_size]
    exact chartPacketWordCircuit_size z hz balanced c 0
  have ho : other.wires.program.size ≤ d * chartWordGateBudget n (inputWordLength j z) :=
    chartPacketWordCircuit_size z hz balanced c j
  have hp : phase.wires.program.size ≤ d * 20 := chartPacketPhaseCircuit_size z hn c side
  have ha : other.adjoint.wires.program.size ≤ other.wires.program.size + d * 2 :=
    matrixAdjointOrdered_size_le other.wires
  have hm₁ : (first.product phase).wires.program.size ≤
      first.wires.program.size + phase.wires.program.size + d * (8 * n + 2) :=
    MatrixCircuit.product_size_le first phase
  have hm₂ : ((first.product phase).product other.adjoint).wires.program.size ≤
      (first.product phase).wires.program.size + other.adjoint.wires.program.size + d *
        (8 * n + 2) :=
    MatrixCircuit.product_size_le (first.product phase) other.adjoint
  unfold chartPacketIncidenceCircuit
  change ((first.product phase).product other.adjoint).wires.program.size ≤ d *
    (26 + 2 * (8 * n + 2) + (inputWordLength 0 z + inputWordLength j z) * (64 + (8 * n + 2)))
  set L := inputWordLength 0 z
  set M := inputWordLength j z
  have hcalc : d * (26 + 2 * (8 * n + 2) + (L + M) * (64 + (8 * n + 2))) =
      d * chartWordGateBudget n L + d * chartWordGateBudget n M + d * 20 + d * 2 + 2 * (d *
        (8 * n + 2)) := by
    unfold chartWordGateBudget
    ring
  rw [hcalc]
  omega

/-- The rank bounds the number of gates in the computed chart compiler by a fixed polynomial. -/
theorem chartPacketTypedPrimal_size_le (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart
      (inputDimension z)) :
    (chartPacketTypedPrimal z hz balanced hn c).program.size ≤ 512 * (inputDimension z + 1)
      ^ 5 := by
  let n := inputDimension z
  let p := chartPacketIncidenceCircuit z hz balanced hn c false
  let q := chartPacketIncidenceCircuit z hz balanced hn c true
  let d := n * n * 2
  let B := 64 + (8 * n + 2)
  let C := 26 + 2 * (8 * n + 2)
  have hsum : inputWordLength 0 z + (inputWordLength 1 z + inputWordLength 2 z) = n * (n - 1) :=
    chartInputWordLength_sum z hz balanced
  have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hL : inputWordLength 0 z + inputWordLength 1 z ≤ n * n := by omega
  have hM : inputWordLength 0 z + inputWordLength 2 z ≤ n * n := by omega
  have hp : p.wires.program.size ≤ d * (C + (n * n) * B) :=
    (chartPacketIncidenceCircuit_size_le z hz balanced hn c false).trans
      (Nat.mul_le_mul_left d (Nat.add_le_add_left (Nat.mul_le_mul_right B hL) C))
  have hq : q.wires.program.size ≤ d * (C + (n * n) * B) :=
    (chartPacketIncidenceCircuit_size_le z hz balanced hn c true).trans
      (Nat.mul_le_mul_left d (Nat.add_le_add_left (Nat.mul_le_mul_right B hM) C))
  have h : (chartPacketTypedPrimal z hz balanced hn c).program.size ≤
      p.wires.program.size + q.wires.program.size + d * 3 := by
    have hpq := orderedTargetWires_size_le p.wires q.wires
    unfold chartPacketTypedPrimal
    exact hpq.trans_eq (congrArg (fun v => p.wires.program.size + q.wires.program.size + v * 3)
      (Nat.mul_comm 2 (n * n)))
  have hcalc : d * (C + (n * n) * B) + d * (C + (n * n) * B) + d * 3 =
      d * (2 * C + 2 * (n * n) * B + 3) := by ring
  apply h.trans
  calc
    _ ≤ d * (C + (n * n) * B) + d * (C + (n * n) * B) + d * 3 := by omega
    _ = d * (2 * C + 2 * (n * n) * B + 3) := hcalc
    _ ≤ (2 * (n + 1) ^ 2) * (256 * (n + 1) ^ 3) := by
      apply Nat.mul_le_mul
      · dsimp only [d]
        nlinarith
      · dsimp only [B, C]
        nlinarith [Nat.zero_le (n * n), Nat.zero_le (n * n * n)]
    _ = _ := by ring

end Sandwich
