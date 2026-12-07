import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafFrame
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.MaskedBankReadout

/-! # Generic indexed dispatch: a bank of `2 ^ t` arms selected by a one-hot mask

`indexedDispatch M arm t Wb Db R`: the mask schedule `M` (result `2 ^ t`) and all arms
(padded to width `max Wb (arm 0).width` and depth `Db`) run side by side on the common input; a
masked bank returns the `R` result bits of the arm whose mask bit is set. -/

namespace RelativizedClasses

open Complexity

/-- Pad an arm to a common depth `Db` (holding its results) and a common width. -/
abbrev dispatchPad (A : LayerSchedule) (Wb Db : ℕ) : LayerSchedule :=
  (A.holdResults (Db - A.depth)).zeroExtend (max Wb A.width) (le_max_right _ _)

/-- All padded arms, each on the common input. -/
abbrev dispatchBank (arm : ℕ → LayerSchedule) (t Wb Db : ℕ) : LayerSchedule :=
  broadcastFamily (fun k => dispatchPad (arm k) Wb Db) (2 ^ t)

/-- Load the mask, then bit `c` of arm `j` into the masked bank's slot `(c, j)`. -/
def dispatchRoute (t Wp wire : ℕ) : AddressedGate :=
  if wire < 2 ^ t then .copy wire
  else .copy (2 ^ t + ((wire - 2 ^ t) % 2 ^ t * Wp + (wire - 2 ^ t) / 2 ^ t))

/-- The dispatch schedule. -/
abbrev indexedDispatch (M : LayerSchedule) (arm : ℕ → LayerSchedule) (t Wb Db R : ℕ)
    : LayerSchedule :=
  (M.parallelPair (dispatchBank arm t Wb Db)).routeInto (maskedBankSchedule t R)
    (dispatchRoute t (max Wb (arm 0).width))

/-- Padding a degree arm preserves its original output bits at the common terminal depth. -/
theorem dispatchPad_contents (A : LayerSchedule) (Wb Db : ℕ) (hD : A.depth ≤ Db)
    (input : Fin A.literalCount → Bool) (c : ℕ) (hc : c < A.resultCount) :
    (dispatchPad A Wb Db).contents input Db c = A.contents input A.depth c := by
  rw [LayerSchedule.contents_zeroExtend]
  have e := A.contents_holdResults (Db - A.depth) input ⟨c, hc⟩ (Db - A.depth) le_rfl
  rwa [Nat.add_sub_of_le hD] at e

/-- **Indexed dispatch.** If the mask output is one-hot at `k`, the dispatch returns the
result bits of `arm k`. -/
theorem indexedDispatch_contents (M : LayerSchedule) (arm : ℕ → LayerSchedule) (t Wb Db R : ℕ)
    (hM : M.resultCount = 2 ^ t)
    (hL : ∀ j, j < 2 ^ t → (arm j).literalCount = M.literalCount)
    (hR : ∀ j, j < 2 ^ t → (arm j).resultCount = R)
    (hW : ∀ j, j < 2 ^ t → (arm j).width ≤ Wb)
    (hD : ∀ j, j < 2 ^ t → (arm j).depth ≤ Db)
    (input : Fin M.literalCount → Bool) (k : Fin (2 ^ t))
    (hmask : ∀ j : Fin (2 ^ t), M.contents input M.depth j.val = true ↔ j = k)
    (b : ℕ) (hb : b < R) :
    (indexedDispatch M arm t Wb Db R).contents input (indexedDispatch M arm t Wb Db R).depth b =
      (arm k.val).contents (fun i => input (Fin.cast (hL k.val k.isLt) i)) (arm k.val).depth b := by
  let fam : ℕ → LayerSchedule := fun j => dispatchPad (arm j) Wb Db
  let Bk := dispatchBank arm t Wb Db
  have h0 : 0 < 2 ^ t := Nat.two_pow_pos t
  have hW0 : (fam 0).width = max Wb (arm 0).width := rfl
  have hWp : max Wb (arm 0).width = Wb := max_eq_left (hW 0 h0)
  have hD0 : (fam 0).depth = Db := by
    change (arm 0).depth + (Db - (arm 0).depth) = Db
    have := hD 0 h0
    omega
  have hLf : ∀ j : Fin (2 ^ t), (fam j.val).literalCount = (fam 0).literalCount := fun j =>
    (hL j.val j.isLt).trans (hL 0 h0).symm
  have hWf : ∀ j : Fin (2 ^ t), (fam j.val).width = (fam 0).width := fun j => by
    change max Wb (arm j.val).width = max Wb (arm 0).width
    rw [max_eq_left (hW j.val j.isLt), hWp]
  have hDf : ∀ j : Fin (2 ^ t), (fam j.val).depth = (fam 0).depth := fun j => by
    rw [hD0]
    change (arm j.val).depth + (Db - (arm j.val).depth) = Db
    have := hD j.val j.isLt
    omega
  have hBL : Bk.literalCount = M.literalCount := hL 0 h0
  let mask : Fin (2 ^ t) → Bool := fun j => M.contents input M.depth j.val
  let records : Fin (2 ^ t) → Fin R → Bool := fun j c =>
    (arm j.val).contents (fun i => input (Fin.cast (hL j.val j.isLt) i)) (arm j.val).depth c.val
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun i : Fin (maskedBankSchedule t R).literalCount =>
      (dispatchRoute t (max Wb (arm 0).width) i.val).eval
        ((M.parallelPair Bk).contents input (M.parallelPair Bk).depth)) =
      maskedBankInputs mask records := by
    funext i
    unfold dispatchRoute maskedBankInputs LayerSchedule.carryInputs
    by_cases hi : i.val < 2 ^ t
    · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval,
        LayerSchedule.parallelPair_left_contents M Bk hBL input (by rw [hM]; exact hi)]
      exact (bitSource_contents mask ⟨i.val, hi⟩).symm
    · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]
      have hi2 : i.val < 2 ^ t + R * 2 ^ t := i.isLt
      let w := i.val - 2 ^ t
      have hw : w < R * 2 ^ t := by omega
      let c : Fin R := ⟨w / 2 ^ t, (Nat.div_lt_iff_lt_mul h0).mpr hw⟩
      let j : Fin (2 ^ t) := ⟨w % 2 ^ t, Nat.mod_lt _ h0⟩
      have hc : c.val < (fam 0).width := by
        rw [hW0, hWp]
        have h1 := hR j.val j.isLt
        have h2 := (arm j.val).resultCount_le
        have h3 := hW j.val j.isLt
        have := c.isLt
        omega
      have e1 := LayerSchedule.parallelPair_right_contents M Bk hBL input
        (i := j.val * max Wb (arm 0).width + c.val) (by
          change _ < 2 ^ t * (fam 0).width
          exact block_address_lt j ⟨c.val, hc⟩)
      rw [hM] at e1
      refine e1.trans ?_
      have e2 := broadcastFamily_contents (family := fam) hLf hWf hDf (input ∘ Fin.cast hBL)
        j ⟨c.val, hc⟩
      refine e2.trans ?_
      rw [hD0]
      have hcR : c.val < (arm j.val).resultCount := by rw [hR j.val j.isLt]; exact c.isLt
      refine (dispatchPad_contents (arm j.val) Wb Db (hD j.val j.isLt) _ c.val hcR).trans ?_
      have hpack := bitSource_contents
        ((bitSource (2 ^ t)).packBlocks fun (b : Fin R) (j : Fin (2 ^ t)) => records j b)
        ⟨w, hw⟩
      change _ = (bitSource (2 ^ t)).packBlocks (fun (b : Fin R) (j : Fin (2 ^ t)) =>
        records j b) ⟨w, hw⟩
      unfold LayerSchedule.packBlocks
      rw [dite_eq_left (show w % 2 ^ t < (bitSource (2 ^ t)).literalCount from Nat.mod_lt _ h0)]
      rfl
  rw [hnext, ← LayerSchedule.eval_eq_contents (maskedBankSchedule t R) _ ⟨b, hb⟩,
    maskedBankSchedule_single mask records k hmask]

end RelativizedClasses
