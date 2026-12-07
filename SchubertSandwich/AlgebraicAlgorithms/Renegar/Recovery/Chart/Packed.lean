import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Read
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.SchedulePacked

/-! # The pure chart root table and its machine registers agree -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- Exact sparse Tarski words and fitting capacities give the packed sign table of the specialized
chart roots. -/
theorem recoveryChartRootRegisters_packed {R : Type*} [CommRing R]
    {S : LayerSchedule} {q t c m D levels slots wordStart bound : ℕ}
    (input : Fin S.literalCount → Bool)
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R)
    (hWordWidth : wordStart + 2 ^ t * 2 ^ q ≤ S.width)
    (hQueryCount : sparseSturmQueryCount m D ≤ 2 ^ t) (hExp : 2 * m ≤ 2 ^ c)
    (hSlots : D ≤ slots) (hPos : 0 < slots) (hSquare : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (hBound : D ≤ 2 ^ bound) (hLeaf : 3 + 1 ≤ 2 ^ q) (hLeafBits : (3 + bound) * 3 + 1 < 2 ^ q)
    (hSample : (p.map f).roots.toFinset.card ≤ D)
    (hWords : ∀ (j : Fin (2 ^ t)) (b : Fin (2 ^ q)),
      S.contents input S.depth (wordStart + (j.val * 2 ^ q + b.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) b) :
    let sample := (p.map f).roots.toFinset
    let hc : Fintype.card sample ≤ slots := (Fintype.card_coe sample).le.trans
      (hSample.trans hSlots)
    let sign := fun x : sample => fun j => SignType.sign (((tests j).map f).eval x.val)
    let T := (recoveryChartNode sign hc levels 0).table
    let root := recoveryChartRootRegisters S q t c m D levels slots wordStart
    RecoveryChildPacked (root.contents input root.depth) 0 slots T.pattern T.query := by
  intro sample hc sign T root
  let A := recoveryLeafSchedule S q D levels slots m wordStart
  let frame := fun r => (recoveryPairLayout q r slots S.width).childWidth
  let pair := recoveryNetworkPair q slots S.width t c m D wordStart
  let N := recoverySignNetwork q slots S.width t c m D wordStart levels levels
  let seed := fun i : Fin (2 ^ levels * frame 0 + S.width) => A.contents input A.depth i.val
  have hWord (j : Fin (2 ^ t)) (b : Fin (2 ^ q)) :
      seed ⟨2 ^ levels * frame 0 + (wordStart + (j.val * 2 ^ q + b.val)), by
        have h := block_address_lt j b
        omega⟩ = modularBit (sturmSparseMomentWords (D := D) f p tests q t j) b :=
    (recoveryLeafSchedule_retained S q D levels slots m wordStart input _).trans (hWords j b)
  have hLeaves (j : Fin (2 ^ levels)) :
      let T := (recoveryChartNode sign hc 0 j.val).table
      RecoveryChildPacked ((bitSource (2 ^ levels * frame 0 + S.width)).contents seed 0)
        (j.val * frame 0) slots T.pattern T.query := by
    have h := recoveryLeafSchedule_packed (levels := levels) (slots := slots) input f p tests hLeaf
      hQueryCount (hSample.trans hBound)
      hLeafBits hWords j
    apply h.shift
    intro b
    let i : Fin (2 ^ levels * frame 0 + S.width) := ⟨j.val * frame 0 + b.val,
      (block_address_lt j b).trans_le (Nat.le_add_right _ _)⟩
    exact bitSource_contents seed i
  let j : Fin (2 ^ (levels - levels)) := ⟨0, Nat.two_pow_pos _⟩
  have hRoot := recoverySignNetwork_packed f p tests hWordWidth hQueryCount hExp hSlots hPos
    hSquare hBits hGram hBound hSample seed hWord hLeaves levels le_rfl j
  have hRoute := A.routeInto_contents N AddressedGate.copy input
  change root.contents input root.depth = N.contents (signMergeNetworkInputs levels S.width frame
    pair levels seed) N.depth at hRoute
  rw [hRoute]
  change RecoveryChildPacked
    (N.contents (signMergeNetworkInputs levels S.width frame pair levels seed) N.depth)
    (0 * frame levels) slots
    (recoveryChartNode sign hc levels (0 * 2 ^ levels)).table.pattern
    (recoveryChartNode sign hc levels (0 * 2 ^ levels)).table.query at hRoot
  simp only [Nat.zero_mul] at hRoot
  let Packed (first : ℕ) : Prop :=
    let table := (recoveryChartNode sign hc levels first).table
    RecoveryChildPacked (N.contents (signMergeNetworkInputs levels S.width frame pair levels
      seed) N.depth)
      0 slots table.pattern table.query
  have hPacked : Packed (0 * 2 ^ levels) := hRoot
  exact Eq.mp (congrArg Packed (Nat.zero_mul (2 ^ levels))) hPacked

end RelativizedClasses
