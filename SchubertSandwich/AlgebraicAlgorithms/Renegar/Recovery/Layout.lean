import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Core

/-! # The two tables of one balanced merge share a fixed shape -/

namespace RelativizedClasses

/-- Lay out a pair of recovery tables with two pattern bits and two exponent bits per local
coordinate and a retained auxiliary suffix. -/
def recoveryPairLayout (q k slots aux : ℕ) : SignMergePairLayout where
  q := q
  slots := slots
  patternBits := 2 ^ k * 2
  queryBits := 2 ^ k * 2
  auxBits := aux

end RelativizedClasses
