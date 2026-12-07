import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Balanced quantifier folds for flat chart rows -/

namespace RelativizedClasses

/-- The first layer checks usability and the second includes the chosen truth polarity. -/
def chartTruthFoldPrepareGate (q layer wire : ℕ) : AddressedGate :=
  let width := 2 ^ q
  if wire < width then
    if layer = 0 then .conj wire (width + wire)
    else .conj wire (2 * width + wire)
  else .copy wire

/-- Combine each row's truth, presence and denominator bits into a flag in two layers. -/
abbrev chartTruthFoldPrepare (q : ℕ) : LayerSchedule where
  width := 3 * 2 ^ q
  depth := 2
  literalCount := 3 * 2 ^ q
  resultCount := 2 ^ q
  literalCount_le := le_rfl
  resultCount_le := Nat.le_mul_of_pos_left _ (by decide)
  gate := chartTruthFoldPrepareGate q

/-- One bit records a usable witness, or a usable counterexample in a universal block. -/
def chartTruthFoldFlag {q : ℕ} (input : Fin (3 * 2 ^ q) → Bool) (row : Fin (2 ^ q)) : Bool :=
  let i := row.val
  have hi := row.isLt
  (input ⟨i, by omega⟩ && input ⟨2 ^ q + i, by omega⟩) &&
    input ⟨2 * 2 ^ q + i, by omega⟩

/-- At depth two the row register contains the row's prepared truth-fold flag. -/
theorem chartTruthFoldPrepare_at {q : ℕ} (input : Fin (3 * 2 ^ q) → Bool) (row : Fin (2 ^ q)) :
    (chartTruthFoldPrepare q).contents input 2 row.val = chartTruthFoldFlag input row := by
  have h := row.isLt
  have h₀ : row.val < 3 * 2 ^ q := by omega
  have h₁ : 2 ^ q + row.val < 3 * 2 ^ q := by omega
  have h₂ : 2 * 2 ^ q + row.val < 3 * 2 ^ q := by omega
  have h₂' : ¬2 * 2 ^ q + row.val < 2 ^ q := by omega
  simp [LayerSchedule.contents, chartTruthFoldPrepareGate, chartTruthFoldFlag, h, h₀, h₁, h₂, h₂',
    AddressedGate.eval]

/-- A universal block complements the disjunction of its counterexample flags. -/
def chartTruthFoldFinalRoute (universal : Bool) (_wire : ℕ) : AddressedGate :=
  if universal then .neg 0 else .copy 0

/-- Disjoin the prepared row flags and negate the result for the universal mode. -/
abbrev chartTruthFoldWorker (q : ℕ) (universal : Bool) : LayerSchedule :=
  ((chartTruthFoldPrepare q).routeInto (balancedDisjunction q) AddressedGate.copy).routeInto
    (bitSource 1) (chartTruthFoldFinalRoute universal)

/-- The circuit uses three registers per row. -/
theorem chartTruthFoldWorker_width (q : ℕ) (universal : Bool) :
    (chartTruthFoldWorker q universal).width = 3 * 2 ^ q := by
  change max (max (3 * 2 ^ q) (2 ^ q)) 1 = _
  have hn : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  rw [max_eq_left (by omega : 2 ^ q ≤ 3 * 2 ^ q), max_eq_left (by omega)]

/-- The circuit evaluates the chart truth fold in exactly `q + 4` layers. -/
theorem chartTruthFoldWorker_depth (q : ℕ) (universal : Bool) :
    (chartTruthFoldWorker q universal).depth = q + 4 := by
  change 2 + (1 + q) + (1 + 0) = _
  omega

/-- Existential mode tests for a true prepared row flag and universal mode negates that test. -/
theorem chartTruthFoldWorker_at {q : ℕ} (universal : Bool) (input : Fin (3 * 2 ^ q) → Bool) :
    (chartTruthFoldWorker q universal).contents input (chartTruthFoldWorker q universal).depth 0 =
      if universal then !decide (∃ row, chartTruthFoldFlag input row = true)
      else decide (∃ row, chartTruthFoldFlag input row = true) := by
  let P := chartTruthFoldPrepare q
  let D := balancedDisjunction q
  let R := P.routeInto D AddressedGate.copy
  have hDisj : R.contents input R.depth 0 = decide (∃ row, chartTruthFoldFlag input row
    = true) := by
    change (P.routeInto D AddressedGate.copy).contents input _ 0 = _
    rw [LayerSchedule.routeInto_contents]
    have hInput : (fun row : Fin D.literalCount =>
        (AddressedGate.copy row.val).eval (P.contents input P.depth)) = chartTruthFoldFlag input :=
      funext (chartTruthFoldPrepare_at input)
    rw [hInput]
    exact (D.eval_eq_contents (chartTruthFoldFlag input) (0 : Fin 1)).symm.trans
      (balancedDisjunction_eval (chartTruthFoldFlag input))
  change (R.routeInto (bitSource 1) (chartTruthFoldFinalRoute universal)).contents input _ 0 = _
  rw [LayerSchedule.routeInto_contents]
  change (bitSource 1).contents
    (fun i => (chartTruthFoldFinalRoute universal i.val).eval (R.contents input R.depth)) 0
      (0 : Fin 1).val = _
  rw [bitSource_contents]
  cases universal <;> simp [chartTruthFoldFinalRoute, AddressedGate.eval, hDisj]

end RelativizedClasses
