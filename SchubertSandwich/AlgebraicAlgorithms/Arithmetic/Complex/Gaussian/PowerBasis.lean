import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ConvolutionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelScheduleFamily

/-! # All Gaussian polynomial powers of the common base -/

namespace RelativizedClasses

open Complexity

/-- The powers have the same allocated frame independently of the exponent. -/
abbrev gaussianBasisWord (q : ℕ) : ℕ := (gaussianPolynomialPower q q 0).width

private abbrev gaussianBasisBank (q : ℕ) : LayerSchedule :=
  parallelScheduleFamily (gaussianPolynomialPower q q) (2 ^ q) (gaussianBasisWord q)
    (gaussianPolynomialPower q q 0).depth

/-- Supply the common polynomial to every exponent block. -/
abbrev gaussianPowerBasis (q : ℕ) : LayerSchedule :=
  (bitSource (2 * (2 ^ q * 2 ^ q))).routeInto (gaussianBasisBank q)
    (fun wire => .copy (wire % gaussianBasisWord q))

/-- Each exponent block returns the full retained coefficient prefix of that power. -/
theorem gaussianPowerBasis_contents {q : ℕ} (p : GaussianModPolynomial q)
    (exponent : Fin (2 ^ q)) (bit : Fin (2 * (2 ^ q * 2 ^ q))) :
    (gaussianPowerBasis q).contents (gaussianPolynomialBits p) (gaussianPowerBasis q).depth
      (exponent.val * gaussianBasisWord q + bit.val) =
      gaussianPolynomialBits (p ^ exponent.val) bit := by
  let f := gaussianPolynomialPower q q
  let op := f 0
  let packed := parallelScheduleInputs (family := f) (width := gaussianBasisWord q)
    (fun _ : Fin (2 ^ q) => gaussianPolynomialBits p)
  have hpack : (fun i : Fin (gaussianBasisBank q).literalCount =>
      (AddressedGate.copy (i.val % gaussianBasisWord q)).eval
        ((bitSource _).contents (gaussianPolynomialBits p) 0)) = packed := by
    rfl
  rw [LayerSchedule.routeInto_contents, hpack]
  let j : Fin (gaussianBasisWord q) := ⟨bit.val, bit.isLt.trans_le op.resultCount_le⟩
  change (gaussianBasisBank q).contents packed op.depth (exponent.val * gaussianBasisWord q
    + j.val) = _
  rw [parallelScheduleFamily_contents (fun _ => rfl) (fun _ => rfl)]
  change (f exponent.val).contents (gaussianPolynomialBits p) (f exponent.val).depth bit.val = _
  rw [← LayerSchedule.eval_eq_contents]
  exact gaussianPolynomialPower_eval exponent.isLt.le p bit

/-- Read the exponent directly from the parallel block address. -/
theorem gaussianPowerBasisDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianPowerBasis (q x)) := by
  let n := DirectoryNat.twoPow hq
  let s := gaussianPolynomialPowerDirectory hq hq (DirectoryNat.constant 0)
  have hbank : LayerDirectory (fun x => gaussianBasisBank (q x)) := by
    apply parallelScheduleFamilyDirectory n s.width s.depth
    intro shape block layer wire hs hb hl hw
    exact (gaussianPolynomialPowerDirectory (hq.comp hs) (hq.comp hs) hb).router id_mem_FP hl hw
  apply (LayerDirectory.source ((DirectoryNat.constant 2).mul (n.mul n))).routeInto hbank
  intro shape layer wire hs _ hw
  exact .copy (hw.mod (s.width.comp hs))

end RelativizedClasses
