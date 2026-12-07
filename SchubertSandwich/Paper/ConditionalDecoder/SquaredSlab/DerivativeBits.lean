import SchubertSandwich.Paper.ConditionalDecoder.SlabDerivativeCoefficient
import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomRouter

/-! # Compact signed coefficients of a squared derivative test -/

namespace Sandwich
open Complexity RelativizedClasses PolynomialSystems

private theorem selectTerm_mem_FP {S T : List Bool → ℕ} {A B : List Bool → List Bool}
    (hs : (fun x => (S x).bits) ∈ FP) (ht : (fun x => (T x).bits) ∈ FP)
    (ha : A ∈ FP) (hb : B ∈ FP) : (fun x => if S x = T x then A x else B x) ∈ FP := by
  simpa only [Nat.fromBitsLE_bits] using selectSlabTerm_mem_FP hs ht ha hb

end Sandwich
