import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Compact
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignGatherSize

/-! # Compact wiring and resource bounds for stable real leaf compaction -/

namespace RelativizedClasses

open Complexity PolynomialSystems WithinExponent

/-- The compact directory reads activity bits, carries the records, and prepends their count. -/
theorem neffCompactLeaves_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q r : List Bool → ℕ} (hq : UnaryFn q) (hr : UnaryFn r) :
    LayerDirectory (fun x => neffCompactLeaves (source x) (q x) (r x)) := by
  let Q := DirectoryNat.twoPow hq
  let N := DirectoryNat.twoPow hr
  let W := (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul Q)
  let total := N.mul W
  have hRows : LayerDirectory (fun x => neffCompactLeafRows (source x) (q x) (r x)) :=
    stableCompactDirectory hs hr W (fun hp _ wi => .copy (wi.mul (W.comp hp)))
      (fun _ _ wi => .copy wi)
  let A := wordSumDirectory hr
  let F := carryAdderDirectory hr
  have hCount : DirectoryRouter (fun x _ wire => neffLeafCountRoute (q x) (r x) wire) := by
    intro shape _ wire hp _ wi
    let f := F.width.comp hp
    exact .branch ((wi.mod f).eq (DirectoryNat.constant 0))
      (.copy ((wi.div f).mul (W.comp hp))) (.constant false)
  have hStage : LayerDirectory (fun x => neffLeafCountStage (source x) (q x) (r x)) :=
    hRows.routeCarryAlong A total hCount (fun _ _ wi => .copy wi)
  apply hStage.routeInto (LayerDirectory.source (Q.add total))
  intro shape _ wire hp _ wi
  let w := Q.comp hp
  exact .branch (wi.lt w) (.branch (wi.lt (N.comp hp)) (.copy wi) (.constant false))
    (.copy ((A.width.comp hp).add (wi.sub w)))

/-- Compaction keeps the original literals and adds two balanced reductions and their routes. -/
theorem neffCompactLeaves_resource (source : LayerSchedule) (q r a : ℕ)
    (hs : source.width ≤ 2 ^ a) :
    let S := neffCompactLeaves source q r
    S.literalCount = source.literalCount ∧
      S.resultCount = 2 ^ q + 2 ^ r * neffRealSplitRecordWidth q ∧
      S.depth = source.depth + (2 * (r * (2 * r + 9)) + 2 * r + 10) ∧
      S.width ≤ 2 ^ (a + 4 * r + q + 8) := by
  intro S
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change source.depth + (1 + (rankMatchingSchedule r).depth) + (1 + r) + (1 + 0) +
      (1 + (wordSumSchedule r).depth) + (1 + 0) = _
    rw [rankMatchingSchedule_depth, wordSumSchedule_depth]
    omega
  · let w := neffRealSplitRecordWidth q
    let n := 2 ^ r
    let b := n * w
    have hQ : WithinExponent q (2 ^ q) := le_rfl
    have hN : WithinExponent r n := le_rfl
    have hThree : WithinExponent 2 3 := by decide
    have hW : WithinExponent (2 + q + 1) w := by
      have h := (WithinExponent.one (2 + q)).add (hThree.mul hQ)
      rwa [max_self] at h
    have hB := hN.mul hW
    have hRank := WithinExponent.add (rankMatchingSchedule_width_le r) hB
    have hSum := WithinExponent.add (productSchedule_width_le r) hB
    change max (max (max (max (max source.width ((rankMatchingSchedule r).width + b))
      (b * n)) b) ((wordSumSchedule r).width + b)) (2 ^ q + b) ≤ _
    exact max_le (max_le (max_le (max_le (max_le
      (WithinExponent.mono hs (by omega)) (hRank.mono (by omega)))
      ((hB.mul hN).mono (by omega))) (hB.mono (by omega)))
      (hSum.mono (by omega))) ((hQ.add hB).mono (by omega))

end RelativizedClasses
