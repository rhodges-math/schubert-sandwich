import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChartDir
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CompactSignRows

/-! # Present a chart row as the previous state's input profile -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Copy just the original test signs from a derivative-first chart row. -/
def qeChildFrameGate (m n d chartBase metadataBase row wire : ℕ) : AddressedGate :=
  let profileWidth := 1 + 2 * m
  if wire = 0 then .constant true
  else if wire < profileWidth then
    .copy (chartBase + (row * samplingTruthFoldStride m n d +
      (1 + 2 * (sampleFactorBound n d + 3) + (wire - 1))))
  else .copy (metadataBase + (wire - profileWidth))

/-- Route one recovered chart row's sign profile and the retained metadata into a child input. -/
abbrev qeChildFrame (S : LayerSchedule) (m n d chartBase metadataBase row saved : ℕ)
    : LayerSchedule :=
  S.routeInto (bitSource (1 + 2 * m + saved)) (qeChildFrameGate m n d chartBase metadataBase row)

/-- Compute the chart row and metadata routing from compact addresses. -/
theorem qeChildFrame_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {m n d chartBase metadataBase row saved : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hChart : DirectoryNat chartBase) (hMetadata : DirectoryNat metadataBase)
    (hr : DirectoryNat row) (hs : DirectoryNat saved) :
    LayerDirectory (fun x => qeChildFrame (S x) (m x) (n x) (d x)
      (chartBase x) (metadataBase x) (row x) (saved x)) := by
  let profileWidth := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul hm)
  let factors := DirectoryNat.sampleFactorBound_field hn hd
  let tests := ((factors.add (.constant 1)).add (hm.add (.constant 2))).congr
    (fun x => (samplingSparseTestOrdinal_size (m x) (n x) (d x)).symm)
  let stride := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul tests)
  let signs := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul (factors.add
    (.constant 3)))
  apply hS.routeInto (LayerDirectory.source (profileWidth.add hs))
  intro shape layer wire hf _ hi
  exact .branch (hi.eq (.constant 0)) (.constant true)
    (.branch (hi.lt (profileWidth.comp hf)) (.copy ((hChart.comp hf).add
      (((hr.mul stride).comp hf).add ((signs.comp hf).add (hi.sub (.constant 1))))))
      (.copy ((hMetadata.comp hf).add (hi.sub (profileWidth.comp hf)))))

/-- Each child input register evaluates its routing gate on the source registers. -/
theorem qeChildFrame_gate (S : LayerSchedule) (m n d chartBase metadataBase row saved : ℕ)
    (input : Fin S.literalCount → Bool) (j : Fin (1 + 2 * m + saved)) :
    let T := qeChildFrame S m n d chartBase metadataBase row saved
    T.contents input T.depth j.val =
      (qeChildFrameGate m n d chartBase metadataBase row j.val).eval (S.contents input
        S.depth) := by
  intro T
  have h := congrFun (LayerSchedule.routeInto_contents S (bitSource (1 + 2 * m + saved))
    (qeChildFrameGate m n d chartBase metadataBase row) input) j.val
  change T.contents input T.depth j.val = _ at h
  exact h.trans (bitSource_contents _ j)

/-- Read every retained metadata bit at its position after the child's sign profile. -/
theorem qeChildFrame_metadata (S : LayerSchedule) (m n d chartBase metadataBase row saved : ℕ)
    (input : Fin S.literalCount → Bool) (i : Fin saved) :
    let T := qeChildFrame S m n d chartBase metadataBase row saved
    T.contents input T.depth (1 + 2 * m + i.val) = S.contents input S.depth (metadataBase +
      i.val) := by
  intro T
  let j : Fin (1 + 2 * m + saved) := ⟨_, Nat.add_lt_add_left i.isLt _⟩
  have h := qeChildFrame_gate S m n d chartBase metadataBase row saved input j
  change T.contents input T.depth (1 + 2 * m + i.val) = _ at h
  rw [h]
  change (qeChildFrameGate m n d chartBase metadataBase row (1 + 2 * m + i.val)).eval _ = _
  unfold qeChildFrameGate
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, AddressedGate.eval]

/-- Read the exact sign profile of the selected chart row from the child frame. -/
theorem qeChildFrame_profile (S : LayerSchedule) (m n d chartBase metadataBase row saved : ℕ)
    (input : Fin S.literalCount → Bool) (profile : Fin m → SignType)
    (hFlags : ∀ i : Fin m,
      SturmProjectionSignAt (S.contents input S.depth) (chartBase + row * samplingTruthFoldStride
        m n d)
        (sampleFactorBound n d + 3 + i.val) (profile i)) :
    let T := qeChildFrame S m n d chartBase metadataBase row saved
    ∀ j : Fin (1 + 2 * m), T.contents input T.depth j.val = qeRetainedRowBits profile j := by
  intro T j
  have hGate := qeChildFrame_gate S m n d chartBase metadataBase row saved input
    (j.castLE (Nat.le_add_right _ _))
  change T.contents input T.depth j.val = _ at hGate
  rw [hGate]
  change (qeChildFrameGate m n d chartBase metadataBase row j.val).eval _ = _
  by_cases hZero : j.val = 0
  · simp only [qeChildFrameGate, qeRetainedRowBits, hZero, ite_true, AddressedGate.eval]
  have hLocal : j.val - 1 < m * 2 := by have h := j.isLt; omega
  let offset : Fin (m * 2) := ⟨j.val - 1, hLocal⟩
  obtain ⟨i, tag, h⟩ := exists_block_address offset
  change j.val - 1 = i.val * 2 + tag.val at h
  have hj : j.val = 1 + (2 * i.val + tag.val) := by omega
  have hTag : qeRetainedRowBits profile j = decide (profile i = if tag.val = 0 then .pos
    else .zero) := by
    rw [show j = ⟨1 + (2 * i.val + tag.val), hj ▸ j.isLt⟩ from Fin.ext hj]
    exact qeRetainedRowBits_tag profile i tag
  rw [qeChildFrameGate, ite_eq_right hZero, ite_eq_left j.isLt, AddressedGate.eval, hTag]
  have hAt : chartBase + (row * samplingTruthFoldStride m n d +
      (1 + 2 * (sampleFactorBound n d + 3) + (j.val - 1))) =
      sturmProjectionSignAddress (chartBase + row * samplingTruthFoldStride m n d)
        (sampleFactorBound n d + 3 + i.val) tag.val := by
    unfold sturmProjectionSignAddress
    omega
  rw [hAt]
  by_cases ht : tag.val = 0
  · simpa only [ht, ite_true] using (hFlags i).1
  · have ht' : tag.val = 1 := by have h := tag.isLt; omega
    simpa only [ht', Nat.one_ne_zero, ite_false] using (hFlags i).2

end RelativizedClasses
