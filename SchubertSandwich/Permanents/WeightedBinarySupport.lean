import SchubertSandwich.Permanents.WeightedBinary

/-! # Original vertices in successive binary edge expansions

The original vertices embed through each successive triple of private vertices.
-/

namespace Permanents

/-- The inclusion of the original vertices after all binary-digit expansions. -/
def binaryExpansionInclusion {ι : Type*} (depth : ℕ) :
    ι ↪ BinaryExpansionIndex ι depth :=
  match depth with
  | 0 => Function.Embedding.refl ι
  | depth + 1 =>
    (⟨fun i => some (some (some i)), by
      intro i j h
      exact Option.some.inj (Option.some.inj (Option.some.inj h))⟩ :
        ι ↪ Option (Option (Option ι))).trans (binaryExpansionInclusion depth)

end Permanents
