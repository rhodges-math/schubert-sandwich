import SchubertSandwich.Permanents.OrientationCode
import SchubertSandwich.Permanents.OrientationGraphRead
import SchubertSandwich.Permanents.OrientationModelSpec

/-! # Address and target bounds for the encoded orientation graph -/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT

/-- Preprocessing emits the bounded exactly-one instance and retains the unary precision. -/
theorem satOrientationWire_code (n : ℕ) (f : CNF) (h : CNFThree f) (s : ℕ) :
    satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true)) =
      pair (boundedCNFCode (exactlyOneCNF n f).1 (exactlyOneCNF n f).2)
        (List.replicate s true) := by
  rw [satOrientationWire, pairFst_pair, pairSnd_pair, exactlyOneCNFCode_boundedCNFCode n f h]

end Permanents
