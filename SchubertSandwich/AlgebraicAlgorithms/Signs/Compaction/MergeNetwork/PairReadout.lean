import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairOutput

/-! # Read the prepared candidate payload at its row and bit addresses -/

namespace RelativizedClasses

/-- Read an addressed candidate pattern bit, returning false beyond the tensor result. -/
def signMergePairPatternRows (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool)
    (row : Fin (2 ^ L.q)) (bit : Fin L.parentPatternBits) : Bool :=
  let i := row.val * L.parentPatternBits + bit.val
  if i < L.patternTensor.resultCount then signMergePairPatternRead L input i else false

/-- Read an addressed candidate query bit, returning false beyond the tensor result. -/
def signMergePairQueryRows (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool)
    (row : Fin (2 ^ L.q)) (bit : Fin L.parentQueryBits) : Bool :=
  let i := row.val * L.parentQueryBits + bit.val
  if i < L.queryTensor.resultCount then signMergePairQueryRead L input i else false

private theorem packBlocks_at_offsets (count width : ℕ) (read : ℕ → Bool) :
    (bitSource width).packBlocks (fun (r : Fin count) (b : Fin width) => read (r.val * width
      + b.val)) =
      fun i : Fin (count * width) => read i.val := by
  funext wire
  obtain ⟨row, bit, he⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, he, block_address_div row bit, block_address_mod row bit,
    dite_eq_left bit.isLt]

/-- In row-major form the pair preparation is exactly the compression input used by the table
proofs. -/
theorem signMergePairCompressionInput_rows (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) :
    signMergePairCompressionBits L M route input =
      signTableCompressionInputs (q := L.q)
        (fun i => signMergePairMomentRead L M route input i.val)
        ((bitSource L.parentPatternBits).packBlocks (signMergePairPatternRows L input))
        ((bitSource L.parentQueryBits).packBlocks (signMergePairQueryRows L input)) := by
  unfold signMergePairCompressionBits signMergePairPatternRows signMergePairQueryRows
  rw [packBlocks_at_offsets (2 ^ L.q) L.parentPatternBits
      (fun i => if i < L.patternTensor.resultCount then signMergePairPatternRead L input i
        else false),
    packBlocks_at_offsets (2 ^ L.q) L.parentQueryBits
      (fun i => if i < L.queryTensor.resultCount then signMergePairQueryRead L input i else false)]

end RelativizedClasses
