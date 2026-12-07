import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionPowerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerCorrect

/-! # The integer common denominator of a homogeneous polynomial power -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The second operand is raised to the prescribed exponent while the first is saved. -/
abbrev denominatorPowerFrame (q exponent : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let S := powerSchedule q exponent q
  (bitSource (2 * n)).routeInto (S.carryAlong n)
    (S.carryRoute (fun wire => .copy (n + wire)) AddressedGate.copy)

/-- Form the product of an original denominator and a raised scaling denominator. -/
def denominatorProductRoute (q exponent wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy ((powerSchedule q exponent q).width + wire)
  else .copy (wire - 2 ^ q)

/-- The denominator is a single modular word whose range is certified by the width lemmas. -/
abbrev scaledPowerDenominator (q exponent : ℕ) : LayerSchedule :=
  (denominatorPowerFrame q exponent).routeInto (productSchedule q) (denominatorProductRoute
    q exponent)

private theorem denominatorPowerFrame_contents {q exponent : ℕ} (h : exponent < 2 ^ q)
    (original scale : Word q) (bit : Fin (2 ^ q)) :
    let S := powerSchedule q exponent q
    let F := denominatorPowerFrame q exponent
    let args := carryInputs (modularBit original) (modularBit scale)
    F.contents args F.depth bit.val = modularBit (scale ^ exponent) bit ∧
      F.contents args F.depth (S.width + bit.val) = modularBit original bit := by
  intro S F args
  let T := bitSource (2 * 2 ^ q)
  have hold : (fun i : Fin (2 ^ q) => (AddressedGate.copy i.val).eval (T.contents args 0)) =
      modularBit original := by
    funext i
    let j : Fin (2 * 2 ^ q) := ⟨i.val, by have h := i.isLt; omega⟩
    change T.contents args 0 j.val = _
    rw [bitSource_contents]
    change carryInputs (modularBit original) (modularBit scale) j = _
    simp only [carryInputs, dite_eq_left (show j.val < 2 ^ q from i.isLt)]
    rfl
  have load : (fun i : Fin (2 ^ q) => (AddressedGate.copy (2 ^ q + i.val)).eval (T.contents
    args 0)) =
      modularBit scale := by
    funext i
    let j : Fin (2 * 2 ^ q) := ⟨2 ^ q + i.val, by have h := i.isLt; omega⟩
    change T.contents args 0 j.val = _
    rw [bitSource_contents]
    change carryInputs (modularBit original) (modularBit scale) j = _
    have hp : ¬ j.val < 2 ^ q := by change ¬ 2 ^ q + i.val < 2 ^ q; omega
    simp only [carryInputs, dite_eq_right hp, j, Nat.add_sub_cancel_left]
  have run := T.routeCarryAlong_contents S (2 ^ q) (fun wire => .copy (2 ^ q + wire))
    AddressedGate.copy args
  change F.contents args F.depth = _ at run
  rw [run, load, hold]
  constructor
  · rw [S.carryAlong_core _ _ (bit.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents _ bit]
    exact powerSchedule_eval h scale bit
  · exact S.carryAlong_retained _ _ le_rfl bit

/-- Homogeneous scaling computes d × e^j exactly modulo the register base. -/
theorem scaledPowerDenominator_eval {q exponent : ℕ} (hexp : exponent < 2 ^ q)
    (original scale : Word q) (bit : Fin (2 ^ q)) :
    (scaledPowerDenominator q exponent).circuit.eval
      (carryInputs (modularBit original) (modularBit scale)) bit =
      modularBit (original * scale ^ exponent) bit := by
  let F := denominatorPowerFrame q exponent
  let args := carryInputs (modularBit original) (modularBit scale)
  have hpacked : (fun j : Fin (productSchedule q).literalCount =>
      (denominatorProductRoute q exponent j.val).eval (F.contents args F.depth)) =
        carryInputs (modularBit original) (modularBit (scale ^ exponent)) := by
    funext j
    unfold denominatorProductRoute carryInputs
    by_cases hj : j.val < 2 ^ q
    · simp only [ite_eq_left hj, dite_eq_left hj, AddressedGate.eval]
      exact (denominatorPowerFrame_contents hexp original scale ⟨j.val, hj⟩).2
    · simp only [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval]
      exact (denominatorPowerFrame_contents hexp original scale
        ⟨j.val - 2 ^ q, by have h := j.isLt; change j.val < 2 * 2 ^ q at h; omega⟩).1
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, hpacked,
    ← LayerSchedule.eval_eq_contents, productSchedule_eval]

/-- The same compact power directory gives all denominator phases. -/
theorem scaledPowerDenominatorDirectory {q exponent : List Bool → ℕ}
    (hq : UnaryFn q) (he : DirectoryNat exponent) :
    LayerDirectory (fun x => scaledPowerDenominator (q x) (exponent x)) := by
  let n := DirectoryNat.twoPow hq
  let D := modularPowerDirectory hq he (DirectoryNat.ofUnary hq)
  have F : LayerDirectory (fun x => denominatorPowerFrame (q x) (exponent x)) := by
    apply (LayerDirectory.source ((DirectoryNat.constant 2).mul n)).routeCarryAlong D n
    · intro shape layer wire hs _ hw
      exact .copy ((n.comp hs).add hw)
    · intro shape layer wire hs _ hw
      exact .copy hw
  apply F.routeInto (productDirectory hq)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .branch (hw.lt w) (.copy ((D.width.comp hs).add hw)) (.copy (hw.sub w))

end RelativizedClasses
