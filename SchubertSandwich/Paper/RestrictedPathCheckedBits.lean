import SchubertSandwich.Paper.RestrictedPathCodec
import SchubertSandwich.Paper.RestrictedPathCorrectness

/-! # Checked strings and their decoded fixed-slot paths -/

noncomputable section

namespace Sandwich

open Encodings

/-- A checked path string has exactly the prescribed witness length. -/
theorem restrictedPathCheck.length {z witness : List Bool} (h : restrictedPathCheck z witness) :
    witness.length = pathWitnessLength z := h.1

attribute [local irreducible] inputDimension inputPermutation pathWitnessEdges restrictedPathCheck

/-- The checked strings are in bijection with the finite paths with fixed idle slots. -/
def checkedWitnessEquiv {z : List Bool} (hn : 0 < inputDimension z)
    (hvalid : ValidPermutationTriple z) (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod) :
    {witness : List Bool // restrictedPathCheck z witness} ≃
      {slots : Fin (inputDimension z - 1) → Fin (inputDimension z) × Fin (inputDimension z) //
        PaddedMonkChain cuts (inputPermutation 0 z hvalid) (inputPermutation 2 z hvalid)
          slots} := by
  let n := inputDimension z
  let u := inputPermutation 0 z hvalid
  let w := inputPermutation 2 z hvalid
  let Checked := {witness : List Bool // restrictedPathCheck z witness}
  let Slots := {slots : Fin (n - 1) → Fin n × Fin n // PaddedMonkChain cuts u w slots}
  let decode : Checked → Slots := fun witness =>
    let h := restrictedPathCheck_endpoints hn witness.property
    ⟨pathWitnessEdges witness.val h,
      ((restrictedPathCheck_iff_paddedChain hvalid cuts hcuts hv h).mp witness.property).2⟩
  apply Equiv.ofBijective decode
  constructor
  · intro a b h
    apply Subtype.ext
    have ha := restrictedPathCheck_endpoints hn a.property
    have hb := restrictedPathCheck_endpoints hn b.property
    have heq : pathWitnessEdges a.val ha = pathWitnessEdges b.val hb := congrArg Subtype.val h
    exact pathWitnessEdges_injective a.property.length b.property.length ha hb heq
  · intro target
    let witness := pathWitnessCode target.val
    have hbound := pathWitnessCode_bounded target.val
    have hdecode : pathWitnessEdges witness hbound = target.val :=
      pathWitnessEdges_pathWitnessCode target.val
    have hchain : PaddedMonkChain cuts u w (pathWitnessEdges witness hbound) := by
      rw [hdecode]
      exact target.property
    have hlen : witness.length = pathWitnessLength z := length_pathWitnessCode target.val
    have hcheck : restrictedPathCheck z witness :=
      (restrictedPathCheck_iff_paddedChain hvalid cuts hcuts hv hbound).mpr ⟨hlen, hchain⟩
    refine ⟨⟨witness, hcheck⟩, Subtype.ext ?_⟩
    exact hdecode

end Sandwich
