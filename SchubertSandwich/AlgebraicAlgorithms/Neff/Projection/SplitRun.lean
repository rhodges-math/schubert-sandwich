import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Attach
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Shape
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.CompactResources
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Resize

/-! # Attach, resize and compact a fixed coordinate-projection arm -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The checked split circuit for one static pair of input and factor degrees. -/
abbrev neffProjectionSplitRun (source : LayerSchedule)
    (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule)
    (q degree normalized width precision numBase stride denBase : ℕ) : LayerSchedule :=
  let s := neffProjectionArmShape degree normalized width precision
  let q₀ := wordExponent s.encode
  let attached := neffProjectionAttach source (family s.encode) q₀ numBase stride denBase
  let resized := neffLeafResize attached q₀ q 0 s.leafCount
  neffCompactLeaves resized q s.treeDepth

/-- Attachment and resize each add one route before compaction. -/
theorem neffProjectionSplitRun_resource (source : LayerSchedule)
    (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule)
    (q degree normalized width precision numBase stride denBase a : ℕ)
    (hSource : source.width ≤ 2 ^ a)
    (hWorker : (family (neffProjectionArmShape degree normalized width precision).encode).width ≤
      2 ^ a) :
    let s := neffProjectionArmShape degree normalized width precision
    let r := s.treeDepth
    let worker := family s.encode
    let S := neffProjectionSplitRun source wordExponent family q degree normalized width precision
      numBase stride denBase
    S.literalCount = source.literalCount ∧
      S.resultCount = 2 ^ q + s.leafCount * neffRealSplitRecordWidth q ∧
      S.depth = source.depth + worker.depth + 2 * (r * (2 * r + 9)) + 2 * r + 12 ∧
      S.width ≤ 2 ^ (max a (r + (2 + q + 1)) + 4 * r + q + 8) := by
  intro s r worker S
  let q₀ := wordExponent s.encode
  let attached := neffProjectionAttach source worker q₀ numBase stride denBase
  let resized := neffLeafResize attached q₀ q 0 s.leafCount
  let cap := max a (r + (2 + q + 1))
  have hW : PolynomialSystems.WithinExponent (2 + q + 1) (neffRealSplitRecordWidth q) := by
    have h₃ : PolynomialSystems.WithinExponent 2 3 := by decide
    have hq : PolynomialSystems.WithinExponent q (2 ^ q) := le_rfl
    have h := (PolynomialSystems.WithinExponent.one (2 + q)).add (h₃.mul hq)
    rwa [max_self] at h
  have hRows : PolynomialSystems.WithinExponent r s.leafCount := le_rfl
  have hResize : resized.width ≤ 2 ^ cap := by
    change max (max source.width worker.width) (s.leafCount * neffRealSplitRecordWidth q) ≤ _
    exact max_le (max_le (PolynomialSystems.WithinExponent.mono hSource (le_max_left _ _))
      (PolynomialSystems.WithinExponent.mono hWorker (le_max_left _ _)))
        ((hRows.mul hW).mono (le_max_right _ _))
  obtain ⟨_, _, hDepth, hRegisters⟩ := neffCompactLeaves_resource resized q r cap hResize
  refine ⟨rfl, rfl, ?_, hRegisters⟩
  change S.depth = resized.depth + _ at hDepth
  have hPrefix : resized.depth = source.depth + (1 + worker.depth) + 1 := rfl
  omega

end RelativizedClasses
