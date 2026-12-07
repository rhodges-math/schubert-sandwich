import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPolynomialEval
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionPowerDirectory

/-! # Compact connection descriptions for dense polynomial evaluation -/

namespace RelativizedClasses

open Complexity

/-- The point power bank retains the coefficient words with offset addressing. -/
theorem polynomialEvalFrameDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun shape => polynomialEvalFrame (q shape)) := by
  let n := DirectoryNat.twoPow hq
  let c := n.mul n
  apply (LayerDirectory.source (n.add c)).routeCarryAlong (powerBankDirectory hq) c
  · intro shape layer wire hs _ hw
    exact .copy hw
  · intro shape layer wire hs _ hw
    exact .copy ((n.comp hs).add hw)

/-- Each term address uses the same exponent index in the original
coefficient bank and the computed power bank. -/
theorem polynomialEvalDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun shape => polynomialEvalSchedule (q shape)) := by
  apply wordProductSumsDirectory (polynomialEvalFrameDirectory hq) hq
  apply wordProductFactorDirectory hq
  intro shape row term factor bit hs _ ht hf hb
  let n := (DirectoryNat.twoPow hq).comp hs
  let b := (powerBankDirectory hq).width.comp hs
  let p := (modularPowerDirectory hq (DirectoryNat.constant 0) (DirectoryNat.ofUnary
    hq)).width.comp hs
  exact .branch (hf.eq (DirectoryNat.constant 0)) (.copy (b.add ((ht.mul n).add hb)))
    (.branch (hf.eq (DirectoryNat.constant 1)) (.copy ((ht.mul p).add hb))
      (.test (hb.eq (DirectoryNat.constant 0))))

end RelativizedClasses
