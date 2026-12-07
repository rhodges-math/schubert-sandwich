import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum
import SchubertSandwich.Encodings.BitCount

/-! # Uniformly locate a layer in a bounded list of variable-depth stages -/

namespace RelativizedClasses

open Complexity Encodings

/-- The first layer of a stage, with one routing layer before each circuit. -/
def recoveryPhaseStart (depth : ℕ → ℕ) (stage : ℕ) : ℕ :=
  ∑ i ∈ Finset.range stage, (depth i + 1)

/-- The next phase starts after the current circuit's depth and one input-routing layer. -/
theorem recoveryPhaseStart_succ (depth : ℕ → ℕ) (stage : ℕ) :
    recoveryPhaseStart depth (stage + 1) = recoveryPhaseStart depth stage + (depth stage + 1) :=
  Finset.sum_range_succ _ _

/-- The start layer increases strictly with the phase index. -/
theorem recoveryPhaseStart_strictMono (depth : ℕ → ℕ) :
    StrictMono (recoveryPhaseStart depth) :=
  strictMono_nat_of_lt_succ (fun i => by rw [recoveryPhaseStart_succ]; omega)

/-- Count completed stages to select the next circuit. -/
def recoveryPhaseIndex (depth : ℕ → ℕ) (count layer : ℕ) : ℕ :=
  ((Finset.range count).filter (fun k => recoveryPhaseStart depth (k + 1) ≤ layer)).card

/-- A layer between consecutive start positions is assigned to that phase. -/
theorem recoveryPhaseIndex_eq (depth : ℕ → ℕ) {count stage layer : ℕ} (hCount : stage < count)
    (hLo : recoveryPhaseStart depth stage ≤ layer) (hHi : layer < recoveryPhaseStart depth
      (stage + 1)) :
    recoveryPhaseIndex depth count layer = stage := by
  unfold recoveryPhaseIndex
  rw [show (Finset.range count).filter (fun k => recoveryPhaseStart depth (k + 1) ≤ layer) =
    Finset.range stage by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨_, h⟩
        by_contra hn
        have hc : stage + 1 ≤ k + 1 := by omega
        exact hHi.not_ge (((recoveryPhaseStart_strictMono depth).monotone hc).trans h)
      · intro h
        refine ⟨h.trans hCount, ?_⟩
        exact ((recoveryPhaseStart_strictMono depth).monotone (Nat.succ_le_of_lt h)).trans hLo]
  exact Finset.card_range _

/-- The decoded recovery phase never exceeds the circuit count. -/
theorem recoveryPhaseIndex_bound (depth : ℕ → ℕ) (count layer : ℕ) :
    recoveryPhaseIndex depth count layer ≤ count :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- The compact input may name the stage in unary without writing any large arrays. -/
def RecoveryIndexedField (field : List Bool → ℕ → ℕ) : Prop :=
  ∀ {shape : List Bool → List Bool} {index : List Bool → ℕ}, shape ∈ FP → UnaryFn index →
    DirectoryNat (fun x => field (shape x) (index x))

/-- Given a unary phase count and fitting clocks, the combined phase start is computable in binary
in polynomial time. -/
theorem recoveryPhaseStart_directory {depth : List Bool → ℕ → ℕ} (hDepth : RecoveryIndexedField
    depth)
    {count width : List Bool → ℕ} (hCount : UnaryFn count) (hWidth : UnaryFn width)
    (hFit : ∀ x j, j < count x → depth x j + 1 < 2 ^ width x) :
    DirectoryNat (fun x => recoveryPhaseStart (depth x) (count x)) := by
  let fields := fun x j => if j < count x then depth x j + 1 else 0
  let idx := UnaryFn.length pairSnd_mem_FP
  have hField : DirectoryNat (fun z => fields (pairFst z) (pairSnd z).length) :=
    DirectoryNat.branch ((DirectoryNat.ofUnary idx).lt (DirectoryNat.ofUnary (hCount.comp
      pairFst_mem_FP)))
      ((hDepth pairFst_mem_FP idx).add (.constant 1)) (.constant 0)
  have hF (x : List Bool) (j : ℕ) : fields x j < 2 ^ width x := by
    unfold fields
    split
    · exact hFit x j ‹j < count x›
    · exact Nat.two_pow_pos _
  apply (DirectoryNat.sumUnary hCount hWidth hField hF).congr
  intro x
  unfold recoveryPhaseStart
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (Finset.mem_range.mp hi)

/-- The global layer directory obtains its current round by counting completed periods. -/
theorem recoveryPhaseIndex_unary {depth : List Bool → ℕ → ℕ} (hDepth : RecoveryIndexedField depth)
    {count width layer : List Bool → ℕ}
    (hCount : UnaryFn count) (hWidth : UnaryFn width) (hLayer : DirectoryNat layer)
    (hFit : ∀ x j, j < count x → depth x j + 1 < 2 ^ width x) :
    UnaryFn (fun x => recoveryPhaseIndex (depth x) (count x) (layer x)) := by
  let E := fun x i => if i < count x then depth x i else 0
  let sel := UnaryFn.index.add (.const 1)
  have hE : RecoveryIndexedField (fun x i => E (pairFst x) i) := by
    intro shape index hs hi
    let shape' := pairFst ∘ shape
    have hs' := mem_FP_comp hs pairFst_mem_FP
    exact DirectoryNat.branch ((DirectoryNat.ofUnary hi).lt (DirectoryNat.ofUnary
      (hCount.comp hs')))
      (hDepth hs' hi) (.constant 0)
  have hWide : ∀ x i, i < (pairSnd x).length + 1 → E (pairFst x) i + 1 < 2 ^ (width (pairFst
    x) + 1) := by
    intro x i _
    unfold E
    split
    · exact (hFit _ _ ‹i < count (pairFst x)›).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · exact Nat.one_lt_pow (by omega) (by decide)
  have hStart := recoveryPhaseStart_directory hE sel ((hWidth.comp pairFst_mem_FP).add
    (.const 1)) hWide
  have hp : FPPred (fun z => recoveryPhaseStart (E (pairFst z)) ((pairSnd z).length + 1) ≤ layer
    (pairFst z)) :=
    hStart.le (hLayer.comp pairFst_mem_FP)
  apply (hCount.count hp).of_eq
  intro x
  unfold recoveryPhaseIndex
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, pairFst_pair, pairSnd_pair, List.length_replicate]
  refine and_congr_right (fun hi => ?_)
  have hEq : recoveryPhaseStart (E x) (i + 1) = recoveryPhaseStart (depth x) (i + 1) := by
    unfold recoveryPhaseStart
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [E, (Nat.lt_of_lt_of_le hj' (Nat.succ_le_of_lt hi))]
  rw [hEq]

end RelativizedClasses
