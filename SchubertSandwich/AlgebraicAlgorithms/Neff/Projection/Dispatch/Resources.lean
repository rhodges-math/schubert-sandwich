import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Capacity

/-! # Common register and depth caps for every projection arm -/

namespace RelativizedClasses

open Complexity PolynomialSystems WithinExponent

private abbrev projectionHeightCap (e : ℕ) := 24 * (e + 1)

private abbrev projectionArmExponent (a b e q : ℕ) :=
  let r := projectionHeightCap e
  max (max a b) (r + (2 + q + 1)) + 4 * r + q + 8

/-- One extra bit in the width exponent leaves room for the saved degree words and guard. -/
def neffProjectionDispatchWorkspace (a b e q : ℕ) : ℕ :=
  2 ^ (max (max (projectionArmExponent a b e q) (q + 1)) (e + q + 4) + 1)

/-- A common clock includes the split, resize, compactor and runtime degree guard. -/
def neffProjectionDispatchClock (b e q : ℕ) : ℕ :=
  let r := projectionHeightCap e
  b + 2 * (r * (2 * r + 9)) + 2 * r + 12 + q + 6

private theorem projectionHeightCap_le {n e : ℕ} (hn : n < 2 ^ e) :
    24 * (n.log2 + 1) ≤ projectionHeightCap e := by
  by_cases h : n = 0
  · subst n
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
  · have hLog := (Nat.log2_lt h).mpr hn
    exact Nat.mul_le_mul_left _ (by omega)

/-- The padded workspace dimensions can be computed in compact binary. -/
theorem neffDispatchWorkspace_directory {a b e q : List Bool → ℕ}
    (ha : UnaryFn a) (hb : UnaryFn b) (he : UnaryFn e) (hq : UnaryFn q) :
    DirectoryNat (fun x => neffProjectionDispatchWorkspace (a x) (b x) (e x) (q x)) := by
  let c := UnaryFn.const
  let r := (c 24).mul (he.add (c 1))
  let raw := ((((ha.max hb).max (r.add (((c 2).add hq).add (c 1)))).add ((c 4).mul r)).add
    hq).add (c 8)
  exact DirectoryNat.twoPow (((raw.max (hq.add (c 1))).max ((he.add hq).add (c 4))).add (c 1))

/-- The common depth has a short unary representation. -/
theorem neffProjectionDispatchClock_unary {b e q : List Bool → ℕ}
    (hb : UnaryFn b) (he : UnaryFn e) (hq : UnaryFn q) :
    UnaryFn (fun x => neffProjectionDispatchClock (b x) (e x) (q x)) := by
  let c := UnaryFn.const
  let r := (c 24).mul (he.add (c 1))
  let main := (c 2).mul (r.mul (((c 2).mul r).add (c 9)))
  exact (((hb.add main).add ((c 2).mul r)).add (c 12)).add hq |>.add (c 6)

private theorem projectionDegreeGuard_resources (q cap degree normalized : ℕ) :
    let G := neffProjectionDegreeGuard q cap degree normalized
    G.width ≤ 2 ^ (q + 1) ∧ G.depth = q + 3 := by
  constructor
  · change max (max (2 * 2 ^ q) ((2 ^ 0 * 2 ^ 0) * 2 ^ (q + 1))) (2 ^ 0 * 2 ^ 0) ≤ _
    simp only [pow_zero, Nat.one_mul]
    have h : 2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ, Nat.mul_comm (2 ^ q) 2]
    rw [h]
    exact max_le (max_le le_rfl le_rfl) (Nat.two_pow_pos _)
  · change 0 + (1 + (q + 1)) + (1 + 0) = _
    omega

private theorem projectionOutput_width_le {e q cap : ℕ} (hCodes : cap < 2 ^ e) :
    WithinExponent (e + q + 4) (neffProjectionDispatchOutputWidth q cap) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hThree : WithinExponent 2 3 := by decide
  have hRecord : WithinExponent (2 + q + 1) (neffRealSplitRecordWidth q) := by
    have h := (WithinExponent.one (2 + q)).add (hThree.mul hN)
    rwa [max_self] at h
  have hRows : WithinExponent e cap := hCodes.le
  exact (hN.add (hRows.mul hRecord)).mono (by omega)

/-- Every padded code fits the same register array and clock, including the zeroed cases. -/
theorem neffProjectionDispatchArm_bounds (src : ℕ) {wordExponent : List Bool → ℕ}
    {family : List Bool → LayerSchedule} {constant power : ℕ}
    (hSplit : ∀ s : NeffRealSplitShape,
      let b := constant * s.parameterSize ^ power
      wordExponent s.encode ≤ b ∧ (family s.encode).depth ≤ b ∧ (family s.encode).width ≤ 2 ^ b)
    (e q cap width precision a : ℕ) (hCodes : cap < 2 ^ e) (hSrc : src ≤ 2 ^ a)
    (ports : NeffProjectionPorts) (index : ℕ) :
    let b := neffProjectionUniformSplitBound constant power cap width precision
    let S := neffProjectionDispatchArm src wordExponent family e q cap width precision ports index
    S.width ≤ neffProjectionDispatchWorkspace a b e q ∧
      S.depth ≤ neffProjectionDispatchClock b e q := by
  intro b S
  let d := index / 2 ^ e
  let n := index % 2 ^ e
  let s := neffProjectionArmShape (min d cap) (min n cap) width precision
  let r := s.treeDepth
  let T := family s.encode
  let A := neffProjectionSplitRun (bitSource src) wordExponent family q (min d cap) (min n cap)
    width precision ports.numerator ports.stride ports.denominator
  let G := neffProjectionDegreeGuard q cap d n
  let W := neffProjectionDispatchOutputWidth q cap
  obtain ⟨_, hTdepth, hTwidth⟩ := neffProjectionUniformSplitBound_spec hSplit width precision
    (min_le_right d cap) (min_le_right n cap)
  have hR : r ≤ projectionHeightCap e :=
    projectionHeightCap_le ((min_le_right n cap).trans_lt hCodes)
  have hSourceCap := WithinExponent.mono hSrc (le_max_left a b)
  have hSplitCap := WithinExponent.mono hTwidth (le_max_right a b)
  obtain ⟨_, _, hAdepth, hAwidth⟩ := neffProjectionSplitRun_resource (bitSource src)
    wordExponent family q (min d cap) (min n cap) width precision ports.numerator ports.stride
    ports.denominator (max a b) hSourceCap hSplitCap
  obtain ⟨hGwidth, hGdepth⟩ := projectionDegreeGuard_resources q cap d n
  have hArm : WithinExponent (projectionArmExponent a b e q) A.width := by
    apply WithinExponent.mono hAwidth
    change max (max a b) (r + (2 + q + 1)) + 4 * r + q + 8 ≤
      max (max a b) (projectionHeightCap e + (2 + q + 1)) + 4 * projectionHeightCap e + q + 8
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (max_le_max le_rfl (Nat.add_le_add_right hR _)) (Nat.mul_le_mul_left _ hR)) q) 8
  have hTwo : WithinExponent (q + 1) (2 * 2 ^ q) := by
    change 2 * 2 ^ q ≤ 2 ^ (q + 1)
    rw [pow_succ, Nat.mul_comm (2 ^ q) 2]
  have hOutput : WithinExponent (e + q + 4) W := projectionOutput_width_le hCodes
  constructor
  · change max (max (max src (A.width + 2 * 2 ^ q)) (G.width + W)) W ≤ _
    unfold neffProjectionDispatchWorkspace
    refine max_le (max_le (max_le ?_ ?_) ?_) ?_
    · exact (hArm.mono (by omega)).narrow A.literalCount_le
    · exact (hArm.add hTwo).mono (by omega)
    · exact (WithinExponent.add hGwidth hOutput).mono (by omega)
    · exact hOutput.mono (by omega)
  · change 0 + (1 + A.depth) + (1 + G.depth) + 1 ≤ _
    change A.depth = 0 + T.depth + 2 * (r * (2 * r + 9)) + 2 * r + 12 at hAdepth
    change G.depth = q + 3 at hGdepth
    change T.depth ≤ b at hTdepth
    rw [hAdepth, hGdepth]
    dsimp only [neffProjectionDispatchClock]
    have hm : r * (2 * r + 9) ≤ projectionHeightCap e * (2 * projectionHeightCap e + 9) := by
      gcongr
    omega

/-- The outer selector adds one parallel input route and a balanced bitwise union. -/
theorem neffProjectionDispatch_resource (source : LayerSchedule) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (e q cap width precision workspace clock : ℕ)
    (ports : NeffProjectionPorts)
    (hWorkspace : (neffProjectionDispatchArm source.width wordExponent family e q cap width
      precision ports 0).width ≤ workspace)
    (hClock : (neffProjectionDispatchArm source.width wordExponent family e q cap width precision
      ports 0).depth ≤ clock) :
    let S := neffProjectionDispatch source wordExponent family e q cap width precision workspace
      clock ports
    S.literalCount = source.literalCount ∧
      S.resultCount = neffProjectionDispatchOutputWidth q cap ∧
      S.depth = source.depth + clock + (e + e) + 3 ∧ S.width = 2 ^ (e + e) * workspace := by
  intro S
  let A := neffProjectionDispatchArm source.width wordExponent family e q cap width precision
    ports 0
  let W := neffProjectionDispatchWorker source.width wordExponent family e q cap width precision
    workspace clock ports 0
  let count := 2 ^ (e + e)
  let bits := neffProjectionDispatchOutputWidth q cap
  have hWidth : W.width = workspace := max_eq_right hWorkspace
  have hDepth : W.depth = clock := Nat.add_sub_of_le hClock
  have hSource : source.width ≤ workspace := A.literalCount_le.trans hWorkspace
  have hBits : bits ≤ workspace := A.resultCount_le.trans hWorkspace
  have hBig : workspace ≤ count * workspace := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change source.depth + (1 + W.depth) + (1 + (e + e)) + 1 = _
    rw [hDepth]
    omega
  · change max (max (max source.width (count * W.width)) (bits * count)) bits = _
    rw [hWidth, max_eq_right (hSource.trans hBig), max_eq_left (show bits * count ≤ _ by
      rw [Nat.mul_comm bits count]
      exact Nat.mul_le_mul_left _ hBits), max_eq_left (hBits.trans hBig)]

end RelativizedClasses
