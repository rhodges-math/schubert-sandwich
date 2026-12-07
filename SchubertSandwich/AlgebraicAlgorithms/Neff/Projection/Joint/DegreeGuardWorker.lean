import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.DegreeGuardDigits

/-! # One guard against both pairs of runtime degree words -/

namespace RelativizedClasses

open Complexity

/-- The degree words from both projections occupy their declared ports. -/
structure NeffJointObservedDegrees (q : ℕ) (ports : NeffJointProjectionPorts) (read : ℕ → Bool)
    (d : NeffJointProjectionDegrees) : Prop where
  real : NeffProjectionObservedDegrees q ports.real read d.realDegree d.realFactorDegree
  imag : NeffProjectionObservedDegrees q ports.imag read d.imagDegree d.imagFactorDegree

/-- One coordinate guard gathers its two degree words from the common snapshot. -/
abbrev neffCoordinateDegreeGuard (size q cap degree normalized : ℕ) (ports : NeffProjectionPorts) :
    LayerSchedule :=
  (bitSource size).routeInto (neffProjectionDegreeGuard q cap degree normalized)
    (neffProjectionDegreeRoute q ports)

/-- Combine the two coordinate guards. Both test the unclamped tuple. -/
def neffJointDegreeGuardWorker (size q cap : ℕ) (ports : NeffJointProjectionPorts)
    (d : NeffJointProjectionDegrees) : LayerSchedule :=
  let R := neffCoordinateDegreeGuard size q cap d.realDegree d.realFactorDegree ports.real
  let I := neffCoordinateDegreeGuard size q cap d.imagDegree d.imagFactorDegree ports.imag
  (R.parallelPair I).routeInto (bitSource 1) (fun _ => .conj 0 1)

private theorem neffCoordinateDegreeGuard_directory {size q cap degree normalized : List Bool → ℕ}
    (hs : DirectoryNat size) (hq : UnaryFn q) (hc : DirectoryNat cap) (hd : DirectoryNat degree)
    (hn : DirectoryNat normalized) {ports : List Bool → NeffProjectionPorts}
    (hPorts : NeffProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffCoordinateDegreeGuard (size x) (q x) (cap x) (degree x)
      (normalized x) (ports x)) := by
  apply (LayerDirectory.source hs).routeInto (neffProjectionDegreeGuard_directory hq hc hd hn)
  intro shape layer wire hShape hLayer hWire
  let word := DirectoryNat.twoPow (hq.comp hShape)
  exact .branch (hWire.lt word) (.copy ((hPorts.degree.comp hShape).add hWire))
    (.copy ((hPorts.normalized.comp hShape).add (hWire.sub word)))

/-- The guard uses only the compact width, port and degree metadata. -/
theorem neffJointDegreeGuardWorker_directory {size q cap : List Bool → ℕ}
    (hs : DirectoryNat size) (hq : UnaryFn q) (hc : DirectoryNat cap)
    {ports : List Bool → NeffJointProjectionPorts} (hPorts : NeffJointProjectionPortDirectory ports)
    {d : List Bool → NeffJointProjectionDegrees} (hd : NeffJointProjectionDegreeDirectory d) :
    LayerDirectory (fun x => neffJointDegreeGuardWorker (size x) (q x) (cap x) (ports x)
      (d x)) := by
  have hR := neffCoordinateDegreeGuard_directory hs hq hc hd.realDegree hd.realFactorDegree
    hPorts.real
  have hI := neffCoordinateDegreeGuard_directory hs hq hc hd.imagDegree hd.imagFactorDegree
    hPorts.imag
  unfold neffJointDegreeGuardWorker
  apply (hR.parallelPair hI).routeInto (LayerDirectory.source (.constant 1))
  intro shape layer wire hShape hLayer hWire
  exact .conj (.constant 0) (.constant 1)

/-- Both input words and all local copies fit the same one-coordinate workspace. -/
theorem neffCoordinateDegreeGuard_dimensions (size q cap degree normalized : ℕ)
    (ports : NeffProjectionPorts) :
    let S := neffCoordinateDegreeGuard size q cap degree normalized ports
    S.literalCount = size ∧ S.resultCount = 1 ∧ S.depth = q + 4 ∧ S.width = max size (2 ^
      (q + 1)) := by
  intro S
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change 0 + (1 + (0 + (1 + (q + 1)) + (1 + 0))) = _
    omega
  · change max size (max (max (2 * 2 ^ q) ((2 ^ 0 * 2 ^ 0) * 2 ^ (q + 1))) (2 ^ 0 * 2 ^ 0)) = _
    simp only [pow_zero, Nat.one_mul]
    have h : 2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ, Nat.mul_comm (2 ^ q) 2]
    rw [h, max_self, max_eq_left (show 1 ≤ 2 ^ (q + 1) from Nat.succ_le_of_lt (Nat.two_pow_pos _))]

private theorem two_single_guards (real imag : LayerSchedule) {size width depth : ℕ}
    (hl : real.literalCount = size) (hr : real.resultCount = 1) (hi : imag.resultCount = 1)
    (hd : real.depth = depth) (hdI : imag.depth = depth)
    (hw : real.width = width) (hwI : imag.width = width) :
    let S := (real.parallelPair imag).routeInto (bitSource 1) (fun _ => .conj 0 1)
    S.literalCount = size ∧ S.resultCount = 1 ∧ S.depth = depth + 3 ∧ S.width = 2 * width := by
  intro S
  have h0 : size ≤ width := by simpa only [hl, hw] using real.literalCount_le
  have hOne : 1 ≤ width := by simpa only [hr, hw] using real.resultCount_le
  have h1 : 0 < width := (by decide : 0 < 1).trans_le hOne
  refine ⟨hl, rfl, ?_, ?_⟩
  · change 0 + (1 + (real.depth + (max real.depth imag.depth - real.depth))) + (1 + 0) + (1 + 0) = _
    rw [hd, hdI, max_self, Nat.sub_self]
    omega
  · change max (max (max real.literalCount (2 * max real.width imag.width))
      (real.resultCount + imag.resultCount)) 1 = _
    rw [hl, hw, hwI, hr, hi, max_self]
    rw [max_eq_right (show size ≤ 2 * width by omega), max_eq_left (show 1 + 1 ≤ 2 * width by
      omega),
      max_eq_left (show 1 ≤ 2 * width by omega)]

/-- Every tuple guard has the same register count and depth. -/
theorem neffJointDegreeGuardWorker_dimensions (size q cap : ℕ) (ports : NeffJointProjectionPorts)
    (d : NeffJointProjectionDegrees) :
    let S := neffJointDegreeGuardWorker size q cap ports d
    S.literalCount = size ∧ S.resultCount = 1 ∧ S.depth = q + 7 ∧
      S.width = 2 * max size (2 ^ (q + 1)) := by
  let R := neffCoordinateDegreeGuard size q cap d.realDegree d.realFactorDegree ports.real
  let I := neffCoordinateDegreeGuard size q cap d.imagDegree d.imagFactorDegree ports.imag
  obtain ⟨hl, hr, hd, hw⟩ := neffCoordinateDegreeGuard_dimensions size q cap d.realDegree
    d.realFactorDegree
    ports.real
  obtain ⟨_, hi, hdI, hwI⟩ := neffCoordinateDegreeGuard_dimensions size q cap d.imagDegree
    d.imagFactorDegree
    ports.imag
  unfold neffJointDegreeGuardWorker
  exact two_single_guards R I hl hr hi hd hdI hw hwI

end RelativizedClasses
