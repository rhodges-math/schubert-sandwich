import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.Profile
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.ZeroDerivative

/-! # The free chart carries derivatives, while the preceding truth circuit reads order zero -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Select the zero-order sign bits and copy the metadata from a derivative profile. -/
def qeZeroDerivativeInputGate (m D wire : ℕ) : AddressedGate :=
  let profileWidth := 1 + 2 * m
  if wire = 0 then .copy 0
  else if wire < profileWidth then
    .copy (1 + (2 * ((wire - 1) / 2 * (D + 1)) + (wire - 1) % 2))
  else .copy (1 + 2 * (m * (D + 1)) + (wire - profileWidth))

/-- Compute each zero-order selector gate from the derivative layout and destination address. -/
theorem qeZeroDerivativeInputGate_directory {m D wire : List Bool → ℕ}
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => qeZeroDerivativeInputGate (m x) (D x) (wire x)) := by
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let profileWidth := one.add (two.mul hm)
  let oldWidth := one.add (two.mul (hm.mul (hD.add one)))
  let w := hi.sub one
  let atom := (w.div two).mul (hD.add one)
  exact .branch (hi.eq (.constant 0)) (.copy (.constant 0))
    (.branch (hi.lt profileWidth) (.copy (one.add ((two.mul atom).add (w.mod two))))
      (.copy (oldWidth.add (hi.sub profileWidth))))

/-- Load the full sign row and route only its zero derivatives into the earlier truth program. -/
abbrev qeFreeTruthChild (S previous : LayerSchedule) (m D d metadataBase row kept : ℕ)
    : LayerSchedule :=
  let packet := qeChildFrame S (m * (D + 1)) 1 d 0 metadataBase row kept
  packet.routeInto previous (qeZeroDerivativeInputGate m D)

/-- Address the free child inputs and the gates of the preceding truth predicate. -/
theorem qeFreeTruthChild_directory {S previous : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (hPrevious : LayerDirectory previous) {m D d metadataBase row kept : List Bool → ℕ}
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hd : DirectoryNat d) (hMeta : DirectoryNat
      metadataBase)
    (hRow : DirectoryNat row) (hKept : DirectoryNat kept) :
    LayerDirectory (fun x => qeFreeTruthChild (S x) (previous x) (m x) (D x) (d x)
      (metadataBase x) (row x) (kept x)) := by
  let hPacket := qeChildFrame_directory hS (hm.mul (hD.add (.constant 1))) (.const 1) hd
    (.constant 0)
    hMeta hRow hKept
  exact hPacket.routeInto hPrevious
    (fun hf _ hi => qeZeroDerivativeInputGate_directory (hm.comp hf) (hD.comp hf) hi)

/-- The selected bits are exactly the truth input for the zero-order profile and metadata. -/
theorem qeZeroDerivativeInputGate_reads {m D kept : ℕ}
    (profile : Fin (m * (D + 1)) → SignType) (metadata : Fin kept → Bool) (read : ℕ → Bool)
    (hProfile : ∀ i : Fin (1 + 2 * (m * (D + 1))), read i.val = qeRetainedRowBits profile i)
    (hMeta : ∀ i : Fin kept, read (1 + 2 * (m * (D + 1)) + i.val) = metadata i)
    (i : Fin (1 + 2 * m + kept)) :
    (qeZeroDerivativeInputGate m D i.val).eval read =
      qeTruthInputBit (fun j => profile (freeChartZeroDerivativeIndex D j)) metadata i.val := by
  let f := fun j => profile (freeChartZeroDerivativeIndex D j)
  by_cases zero : i.val = 0
  · simp only [qeZeroDerivativeInputGate, zero, ite_true, AddressedGate.eval]
    have h := hProfile ⟨0, by omega⟩
    change read 0 = true at h
    exact h.trans (by
      simp only [qeTruthInputBit, dite_eq_left (show 0 < 1 + 2 * m by omega)]
      rfl)
  by_cases inside : i.val < 1 + 2 * m
  · let j : Fin (1 + 2 * m) := ⟨i.val, inside⟩
    let w : Fin (m * 2) := ⟨i.val - 1, by omega⟩
    obtain ⟨a, b, hw⟩ := exists_block_address w
    change i.val - 1 = a.val * 2 + b.val at hw
    have hi : i.val = 1 + (2 * a.val + b.val) := by omega
    have hDiv : (i.val - 1) / 2 = a.val := by rw [hw, block_address_div a b]
    have hMod : (i.val - 1) % 2 = b.val := by rw [hw, block_address_mod a b]
    let a₀ := freeChartZeroDerivativeIndex D a
    let addr : Fin (1 + 2 * (m * (D + 1))) :=
      ⟨1 + (2 * a₀.val + b.val), by have h := block_address_lt a₀ b; omega⟩
    have hOut := (hProfile addr).trans (qeRetainedRowBits_tag profile a₀ b)
    rw [qeZeroDerivativeInputGate, ite_eq_right zero, ite_eq_left inside, AddressedGate.eval,
      hDiv, hMod]
    refine hOut.trans ?_
    change decide (f a = if b.val = 0 then .pos else .zero) = qeTruthInputBit f metadata j.val
    rw [qeTruthInputBit_sign f metadata j]
    have hj : j = ⟨1 + (2 * a.val + b.val), hi ▸ inside⟩ := Fin.ext hi
    rw [hj, qeRetainedRowBits_tag]
  · let j : Fin kept := ⟨i.val - (1 + 2 * m), by have h := i.isLt; omega⟩
    have hj : i.val = 1 + 2 * m + j.val := by dsimp only [j]; omega
    rw [qeZeroDerivativeInputGate, ite_eq_right zero, ite_eq_right inside, AddressedGate.eval]
    exact (hMeta j).trans (by rw [hj, qeTruthInputBit_metadata])

/-- The free child reads the preceding predicate on the zero-order signs of a recovered row. -/
theorem qeFreeTruthChild_bit (S previous : LayerSchedule) (m D d metadataBase row kept : ℕ)
    (input : Fin S.literalCount → Bool) (profile : Fin (m * (D + 1)) → SignType)
    (metadata : Fin kept → Bool) (hCount : previous.literalCount = 1 + 2 * m + kept)
    (hFlags : ∀ i : Fin (m * (D + 1)),
      SturmProjectionSignAt (S.contents input S.depth) (0 + row * samplingTruthFoldStride
        (m * (D + 1)) 1 d)
        (sampleFactorBound 1 d + 3 + i.val) (profile i))
    (hMeta : ∀ i : Fin kept, S.contents input S.depth (metadataBase + i.val) = metadata i) :
    let T := qeFreeTruthChild S previous m D d metadataBase row kept
    T.contents input T.depth 0 = previous.contents
      (fun i => qeTruthInputBit (fun j => profile (freeChartZeroDerivativeIndex D j))
        metadata i.val)
      previous.depth 0 := by
  intro T
  let tests := m * (D + 1)
  let P := qeChildFrame S tests 1 d 0 metadataBase row kept
  have hProfile := qeChildFrame_profile S tests 1 d 0 metadataBase row kept input profile hFlags
  have hSaved (i : Fin kept) : P.contents input P.depth (1 + 2 * tests + i.val) = metadata i :=
    (qeChildFrame_metadata S tests 1 d 0 metadataBase row kept input i).trans (hMeta i)
  have hInputs (i : Fin previous.literalCount) :
      (qeZeroDerivativeInputGate m D i.val).eval (P.contents input P.depth) =
        qeTruthInputBit (fun j => profile (freeChartZeroDerivativeIndex D j)) metadata i.val :=
    qeZeroDerivativeInputGate_reads profile metadata (P.contents input P.depth) hProfile hSaved
      (i.cast hCount)
  change (P.routeInto previous (qeZeroDerivativeInputGate m D)).contents input _ 0 = _
  rw [LayerSchedule.routeInto_contents, funext hInputs]

end RelativizedClasses
