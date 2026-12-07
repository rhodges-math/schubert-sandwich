import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankGrid
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Retain side registers while evaluating the Gram pencil -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev pencilBlocks (q : ℕ) := (densePolynomialLinearOp q true).replicate (2 ^ q)

end RelativizedClasses
