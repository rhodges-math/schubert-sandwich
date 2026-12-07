import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.ChildFrame

/-! # Route the stored sign bits of candidate rows into stable compaction -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Strip the chart-specific prefix, keeping an occupied bit and the test signs. -/
def qeFreeAcceptedPayloadGate (tests n d chartBase wire : ℕ) : AddressedGate :=
  let width := 1 + 2 * tests
  qeChildFrameGate tests n d chartBase 0 (wire / width) (wire % width)

/-- Address the presence and test sign bits given to stable output compaction. -/
theorem qeFreeAcceptedPayloadGate_directory {tests n d chartBase : List Bool → ℕ}
    (ht : DirectoryNat tests) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hb : DirectoryNat chartBase) :
    DirectoryRouter (fun x _ wire => qeFreeAcceptedPayloadGate (tests x) (n x) (d x) (chartBase
      x) wire) := by
  intro shape _ wire hf _ hw
  let c := DirectoryNat.constant
  let width := (c 1).add ((c 2).mul (ht.comp hf))
  let row := hw.div width
  let bit := hw.mod width
  let factor := (DirectoryNat.sampleFactorBound_field hn hd).comp hf
  let count := ((DirectoryNat.sampleFactorBound_field hn hd).add (c 1)).add (ht.add (c 2))
  let testCount := count.congr (fun x => (samplingSparseTestOrdinal_size (tests x) (n x)
    (d x)).symm)
  let stride := (c 1).add ((c 2).mul (testCount.comp hf))
  let profile := (c 1).add ((c 2).mul (factor.add (c 3)))
  exact .branch (bit.eq (c 0)) (.constant true)
    (.branch (bit.lt width) (.copy ((hb.comp hf).add ((row.mul stride).add (profile.add
      (bit.sub (c 1))))))
      (.copy ((c 0).add (bit.sub width))))

/-- The packet written for an accepted row contains its exact profile. -/
theorem qeFreeAcceptedPayloadGate_read (source : LayerSchedule) (tests n d chartBase : ℕ)
    (input : Fin source.literalCount → Bool) {rows : ℕ} (i : Fin rows) (j : Fin (1 + 2 * tests))
    (profile : Fin tests → SignType)
    (hFlags : ∀ k : Fin tests,
      SturmProjectionSignAt (source.contents input source.depth)
        (chartBase + i.val * samplingTruthFoldStride tests n d)
        (sampleFactorBound n d + 3 + k.val) (profile k)) :
    (qeFreeAcceptedPayloadGate tests n d chartBase (i.val * (1 + 2 * tests) + j.val)).eval
      (source.contents input source.depth) = qeRetainedRowBits profile j := by
  unfold qeFreeAcceptedPayloadGate
  dsimp only
  rw [block_address_div i j, block_address_mod i j]
  exact (qeChildFrame_gate source tests n d chartBase 0 i.val 0 input j).symm.trans
    (qeChildFrame_profile source tests n d chartBase 0 i.val 0 input profile hFlags j)

end RelativizedClasses
