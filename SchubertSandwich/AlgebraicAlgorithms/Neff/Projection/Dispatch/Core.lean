import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.ArmRead

/-! # Select the degree arm in a uniform parallel bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Unused degree codes run an in-cap circuit, with an always-false guard. -/
abbrev neffProjectionDispatchArm (sourceWidth : ℕ) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (e q cap width precision : ℕ)
    (ports : NeffProjectionPorts) (index : ℕ) : LayerSchedule :=
  let d := index / 2 ^ e
  let n := index % 2 ^ e
  let arm := neffProjectionSplitRun (bitSource sourceWidth) wordExponent family q
    (min d cap) (min n cap) width precision ports.numerator ports.stride ports.denominator
  neffProjectionGuardedArm arm sourceWidth q cap d n ports

/-- A common frame pads all the arm workspaces and their completion times. -/
abbrev neffProjectionDispatchWorker (sourceWidth : ℕ) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (e q cap width precision workspace clock : ℕ)
    (ports : NeffProjectionPorts) (index : ℕ) : LayerSchedule :=
  let arm := neffProjectionDispatchArm sourceWidth wordExponent family e q cap width precision
    ports index
  (arm.zeroExtend (max arm.width workspace) (le_max_left _ _)).holdResults (clock - arm.depth)

/-- Every arm receives the same source registers. A balanced union selects its guarded answer. -/
def neffProjectionDispatch (source : LayerSchedule) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (e q cap width precision workspace clock : ℕ)
    (ports : NeffProjectionPorts) : LayerSchedule :=
  let worker := neffProjectionDispatchWorker source.width wordExponent family e q cap width
    precision workspace clock ports
  let arms := sturmSharedInputBank source (2 ^ (e + e)) worker
  sturmWordDisjunction arms (e + e) (neffProjectionDispatchOutputWidth q cap)
    (fun bit arm => arm * (worker 0).width + bit)

private theorem binaryWidth (n : ℕ) : n.log2 + 1 = max 1 n.size := by
  by_cases hz : n = 0
  · subst n
    decide
  rw [max_eq_right (Nat.size_pos.mpr (Nat.pos_of_ne_zero hz))]
  apply Nat.le_antisymm
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hz).2 (Nat.lt_size_self n))
  · exact Nat.size_le.mpr ((Nat.log2_lt hz).1 (Nat.lt_succ_self _))

private theorem neffProjectionIndexedRun_directory {source : List Bool → LayerSchedule}
    (hSource : LayerDirectory source) {wordExponent : List Bool → ℕ}
    (hExponent : UnaryFn wordExponent) {family : List Bool → LayerSchedule}
    (hFamily : LayerDirectory family) {q degree normalized width precision : List Bool → ℕ}
    (hQ : UnaryFn q) (hDegree : DirectoryNat degree) (hNormalized : DirectoryNat normalized)
    (hWidth : DirectoryNat width) (hPrecision : DirectoryNat precision)
    {ports : List Bool → NeffProjectionPorts} (hPorts : NeffProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffProjectionSplitRun (source x) wordExponent family (q x) (degree x)
      (normalized x) (width x) (precision x) (ports x).numerator (ports x).stride
      (ports x).denominator) := by
  let s x := neffProjectionArmShape (degree x) (normalized x) (width x) (precision x)
  let q₀ x := wordExponent (s x).encode
  let B x := family (s x).encode
  let r x := 24 * ((normalized x).log2 + 1)
  have hEncode := neffProjectionArmShape_encode_mem_FP hDegree hNormalized hWidth hPrecision
  have hQ₀ : UnaryFn q₀ := hExponent.comp hEncode
  have hB : LayerDirectory B := neffProjectionArm_directory hDegree hNormalized hWidth
    hPrecision hFamily
  have hR : UnaryFn r := (((UnaryFn.const 24).mul
    ((UnaryFn.const 1).max hNormalized.size_unary))).of_eq (fun x => by simp only [r, binaryWidth])
  have hAttach := neffProjectionAttach_directory hSource hB hQ₀ hPorts.numerator hPorts.stride
    hPorts.denominator
  have hResize := neffLeafResize_directory hAttach hQ₀ hQ (DirectoryNat.constant 0)
    (DirectoryNat.twoPow hR)
  exact neffCompactLeaves_directory hResize hQ hR

/-- Degree codes are decoded locally. Each arm directory uses only its compact addresses. -/
theorem neffProjectionDispatchArm_directory {wordExponent : List Bool → ℕ}
    (hExponent : UnaryFn wordExponent) {family : List Bool → LayerSchedule}
    (hFamily : LayerDirectory family) {sourceWidth e q cap width precision index : List Bool → ℕ}
    (hSource : DirectoryNat sourceWidth) (hE : UnaryFn e) (hQ : UnaryFn q)
    (hCap : DirectoryNat cap) (hWidth : DirectoryNat width) (hPrecision : DirectoryNat precision)
    {ports : List Bool → NeffProjectionPorts} (hPorts : NeffProjectionPortDirectory ports)
    (hIndex : DirectoryNat index) :
    LayerDirectory (fun x => neffProjectionDispatchArm (sourceWidth x) wordExponent family (e x)
      (q x) (cap x) (width x) (precision x) (ports x) (index x)) := by
  let N := DirectoryNat.twoPow hE
  let d := hIndex.div N
  let n := hIndex.mod N
  exact neffProjectionGuardedArm_directory
    (neffProjectionIndexedRun_directory (LayerDirectory.source hSource) hExponent hFamily
      hQ (d.min hCap) (n.min hCap) hWidth hPrecision hPorts) hSource hQ hCap d n hPorts

private theorem neffProjectionPorts_comp {ports : List Bool → NeffProjectionPorts}
    (h : NeffProjectionPortDirectory ports) {shape : List Bool → List Bool} (hs : shape ∈ FP) :
    NeffProjectionPortDirectory (fun x => ports (shape x)) :=
  ⟨h.numerator.comp hs, h.stride.comp hs, h.denominator.comp hs, h.degree.comp hs,
    h.normalized.comp hs⟩

/-- Width and depth padding and the final disjunction all have uniform local addresses. -/
theorem neffProjectionDispatch_directory {source : List Bool → LayerSchedule}
    (hSource : LayerDirectory source) {wordExponent : List Bool → ℕ} (hExponent : UnaryFn
      wordExponent)
    {family : List Bool → LayerSchedule} (hFamily : LayerDirectory family)
    {e q cap width precision workspace clock : List Bool → ℕ} (hE : UnaryFn e) (hQ : UnaryFn q)
    (hCap : DirectoryNat cap) (hWidth : DirectoryNat width) (hPrecision : DirectoryNat precision)
    (hWorkspace : DirectoryNat workspace) (hClock : DirectoryNat clock)
    {ports : List Bool → NeffProjectionPorts} (hPorts : NeffProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffProjectionDispatch (source x) wordExponent family (e x) (q x)
      (cap x) (width x) (precision x) (workspace x) (clock x) (ports x)) := by
  let worker x i := neffProjectionDispatchWorker (source x).width wordExponent family (e x) (q x)
    (cap x) (width x) (precision x) (workspace x) (clock x) (ports x) i
  have hWorker {shape : List Bool → List Bool} {index : List Bool → ℕ} (hs : shape ∈ FP)
      (hi : DirectoryNat index) : LayerDirectory (fun x => worker (shape x) (index x)) := by
    have hArm := neffProjectionDispatchArm_directory hExponent hFamily (hSource.width.comp hs)
      (hE.comp hs) (hQ.comp hs) (hCap.comp hs) (hWidth.comp hs) (hPrecision.comp hs)
      (neffProjectionPorts_comp hPorts hs) hi
    exact (hArm.zeroExtend (hArm.width.max (hWorkspace.comp hs)) (fun _ => le_max_left _ _))
      |>.holdResults ((hClock.comp hs).sub hArm.depth)
  have h0 : LayerDirectory (fun x => worker x 0) := hWorker id_mem_FP (DirectoryNat.constant 0)
  let height := hE.add hE
  let bank := sturmSharedInputBankDirectory (worker := worker) hSource
    (DirectoryNat.twoPow height) h0 (fun hs hi => hWorker hs hi)
  let N := DirectoryNat.twoPow hQ
  let W := (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul N)
  exact sturmWordDisjunctionDirectory bank height (N.add (hCap.mul W))
    (addr := fun x bit i => i * (worker x 0).width + bit)
    (fun hs hb hi => (hi.mul (h0.width.comp hs)).add hb)

end RelativizedClasses
