import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Directory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Workers
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PhaseBounds

/-! # The number of balanced merge rounds may vary with the chart shape -/

namespace RelativizedClasses

open Complexity

/-- A variable recovery round has a polynomial-time directory given the compact layouts and word
addresses. -/
theorem recoveryRoundWorkerDirectory {q slots aux t c m D wordStart levels r : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c) (hk : UnaryFn r) (hl : UnaryFn levels)
    (hs : DirectoryNat slots) (ha : DirectoryNat aux) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hWord : DirectoryNat wordStart) :
    LayerDirectory (fun x => recoveryRoundWorker (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
      (wordStart x) (levels x) (r x)) := by
  let pair := fun x => recoveryNetworkPair (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
    (wordStart x) (r x)
  let cst := DirectoryNat.constant
  let frame {k : List Bool → ℕ} (h : UnaryFn k) :
      DirectoryNat (fun x => recoveryMergeFrameWidth (q x) (slots x) (aux x) (k x)) :=
    let bits := ((DirectoryNat.twoPow h).mul (cst 2)).add (cst 1)
    (hs.mul bits).add (hs.mul bits)
  let next := hk.add (.const 1)
  let cols := DirectoryNat.twoPow (hl.sub next)
  let width := frame hk
  let nextWidth := frame next
  let seed := LayerDirectory.source ((cols.mul ((cst 2).mul width)).add ha)
  have hPair0 : LayerDirectory (fun x => pair x 0) :=
    recoveryNetworkPairDirectory hq ht hc hk hs ha hm hD hWord (.constant 0)
  have hRouter : SignMergePairRouter pair :=
    recoveryNetworkPairRouter hq ht hc hk hs ha hm hD hWord
  exact signMergeRoundDirectory seed hPair0 hRouter width nextWidth cols ha

/-- The common recovery workspace is computable in polynomial time from the circuit directory and
unary address cap. -/
theorem recoveryWorkersWidth_directory {workers : List Bool → ℕ → LayerSchedule}
    (hWorkers : RecoveryIndexedSchedule workers) {count literals cap : List Bool → ℕ}
    (hCount : UnaryFn count) (hLit : DirectoryNat literals) (hCap : UnaryFn cap)
    (hBounds : ∀ x j, j < count x → (workers x j).width < 2 ^ cap x) :
    DirectoryNat (fun x => recoveryWorkersWidth (workers x) (count x) (literals x)) := by
  let g := fun x i => if i < count x then (workers x i).width else 0
  let i := UnaryFn.length pairSnd_mem_FP
  have hG : DirectoryNat (fun z => g (pairFst z) (pairSnd z).length) :=
    DirectoryNat.branch ((DirectoryNat.ofUnary i).lt (DirectoryNat.ofUnary (hCount.comp
      pairFst_mem_FP)))
      (hWorkers pairFst_mem_FP i).width (.constant 0)
  have hFit (z : List Bool) (j : ℕ) : g z j < 2 ^ cap z := by
    unfold g
    split
    · exact hBounds z j ‹j < count z›
    · exact Nat.two_pow_pos _
  apply hLit.add
  apply (DirectoryNat.sumUnary hCount hCap hG hFit).congr
  intro x
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (Finset.mem_range.mp hj)

/-- The variable-depth recovery merge network has a polynomial-time directory on its compact
parameters. -/
theorem recoveryVariableNetwork_directory {q slots aux t c m D wordStart levels : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c) (hl : UnaryFn levels)
    (hs : DirectoryNat slots) (ha : DirectoryNat aux) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hWord : DirectoryNat wordStart) :
    LayerDirectory (fun x => recoveryVariableNetwork (q x) (slots x) (aux x) (t x) (c x)
      (m x) (D x) (wordStart x) (levels x)) := by
  let workers := fun x => recoveryRoundWorker (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
    (wordStart x) (levels x)
  have hWorkers : RecoveryIndexedSchedule workers := by
    intro shape index hShape hIdx
    exact recoveryRoundWorkerDirectory (hq.comp hShape) (ht.comp hShape) (hc.comp hShape)
      hIdx (hl.comp hShape) (hs.comp hShape) (ha.comp hShape) (hm.comp hShape) (hD.comp hShape)
        (hWord.comp hShape)
  obtain ⟨cap, hCap, hDepth, hWidth⟩ := hWorkers.binaryBounds hl
  let n := DirectoryNat.twoPow hl
  let child {r : List Bool → ℕ} (hr : UnaryFn r) :=
    let stride := ((DirectoryNat.twoPow hr).mul (.constant 2)).add (.constant 1)
    (hs.mul stride).add (hs.mul stride)
  let hLit := (n.mul (child (UnaryFn.const 0))).add ha
  let hRes := (child hl).add ha
  let hW := recoveryWorkersWidth_directory hWorkers hl hLit hCap hWidth
  exact recoveryWorkerSchedule_directory hWorkers hl hLit hRes hW hCap (fun _ =>
    Nat.le_add_right _ _)
    (fun x => recoveryNetworkResult_fits (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
      (wordStart x) (levels x))
    hDepth

end RelativizedClasses
