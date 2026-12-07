import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Factor

/-! # Shape-only addresses for the degree-indexed real split schedules -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- An arm fixes both the original and normalized degree in its directory. -/
def neffProjectionArmShape (degree normalized width precision : ℕ) : NeffRealSplitShape :=
  let bits := integerMonicFactorCoefficientBits degree width
  let separation := integerRootSeparationBits normalized bits
  ⟨neffInputRecursionBudget normalized (width + 1) separation precision, bits + 1⟩

/-- The short shape of an arm can be computed from its numerical address. -/
theorem neffProjectionArmShape_encode_mem_FP
    {degree normalized width precision : List Bool → ℕ} (hd : DirectoryNat degree)
    (hn : DirectoryNat normalized) (hw : DirectoryNat width) (hp : DirectoryNat precision) :
    (fun x => (neffProjectionArmShape (degree x) (normalized x) (width x) (precision x)).encode)
      ∈ FP := by
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let bits := hw.add (((hd.add ((hw.add one).mul hd)).add one).mul hd)
  let sep := (bits.mul hn).add ((bits.add ((bits.add two).mul hn)).mul hn)
  exact mem_FP_pair hn
    (mem_FP_pair ((hw.add one).add two)
      (mem_FP_pair (sep.add (.constant 10))
        (mem_FP_pair (((hp.add sep).add hn).add (.constant 7)) (bits.add one))))

/-- A split schedule's directory can be queried at one of the prepared degree arms. -/
theorem neffProjectionArm_directory
    {degree normalized width precision : List Bool → ℕ} (hd : DirectoryNat degree)
    (hn : DirectoryNat normalized) (hw : DirectoryNat width) (hp : DirectoryNat precision)
    {family : List Bool → LayerSchedule} (hFamily : LayerDirectory family) :
    LayerDirectory (fun x => family (neffProjectionArmShape (degree x) (normalized x) (width x)
      (precision x)).encode) := by
  have h := neffProjectionArmShape_encode_mem_FP hd hn hw hp
  refine ⟨hFamily.literalCount.comp h, hFamily.resultCount.comp h, hFamily.depth.comp h,
    hFamily.width.comp h, ?_⟩
  intro shape layer wire hShape hLayer hWire
  exact hFamily.router (mem_FP_comp hShape h) hLayer hWire

end RelativizedClasses
