import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWordValues
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketPhaseSpec

/-! # Packet coordinate labels agree with the increasing incidence source order -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence Schubert.FinPermutation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputPermutation
    inputWordPermutation
  canonicalReducedWord

/-- A chart compiler's three word entries use the incidence words in order. -/
def packetIncidenceWord {n : ℕ} (words : IncidenceWords n) (j : Fin 3) : List (Fin (n - 1)) :=
  Fin.cases words.first (Fin.cases words.second (fun _ => words.third)) j

/-- Route an occurrence in one word to the corresponding item in the three-block sum. -/
def packetIncidenceOccurrence {n : ℕ} (words : IncidenceWords n) (j : Fin 3) :
    Fin (packetIncidenceWord words j).length →
      Fin words.first.length ⊕ (Fin words.second.length ⊕ Fin words.third.length) :=
  Fin.cases (motive := fun k => Fin (packetIncidenceWord words k).length → _) Sum.inl
    (Fin.cases (motive := fun k => Fin (packetIncidenceWord words k.succ).length → _)
      (fun i => Sum.inr (Sum.inl i)) (fun _ i => Sum.inr (Sum.inr i))) j

/-- The selected incidence list is the canonical reduced word read by the raw input coder. -/
theorem packetIncidenceWord_eq (z : List Bool) (hz : ValidPermutationTriple z) (j : Fin 3) :
    packetIncidenceWord (schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz)) j = canonicalReducedWord (inputWordPermutation j z hz) := by
  fin_cases j
  · exact congrArg canonicalReducedWord (inputWordPermutation_first z hz).symm
  · exact congrArg canonicalReducedWord (inputWordPermutation_second z hz).symm
  · exact congrArg canonicalReducedWord (inputWordPermutation_third z hz).symm

/-- The word count used by the packet is the length of the corresponding geometric word. -/
theorem packetIncidenceWord_length (z : List Bool) (hz : ValidPermutationTriple z) (j : Fin 3) :
    inputWordLength j z =
      (packetIncidenceWord (schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz)) j).length := by
  rw [packetIncidenceWord_eq, canonicalReducedWord_length, inputWordLength_eq]

/-- A label read at a valid occurrence is the label of the list used by the source coordinates. -/
theorem packetIncidenceWord_label (z : List Bool) (hz : ValidPermutationTriple z) (j : Fin 3)
    (i : Fin (inputWordLength j z)) :
    let words := schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz)
    inputWordLabel j i.val z =
      ((packetIncidenceWord words j).get (finCongr (packetIncidenceWord_length z hz j) i)).val := by
  dsimp only
  rw [inputWordLabel_eq j i.val z hz i.isLt]
  let W := packetIncidenceWord (schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz)) j
  have he : W = canonicalReducedWord (inputWordPermutation j z hz) := packetIncidenceWord_eq z hz j
  have hlen : inputWordLength j z = W.length := packetIncidenceWord_length z hz j
  have hi : i.val < W.length := hlen ▸ i.isLt
  have hmap : i.val < (W.map Fin.val).length := by rw [List.length_map]; exact hi
  rw [← he, List.getD_eq_getElem _ _ hmap, List.getElem_map]
  rfl

/-- The physical offset increments past precisely the preceding two word blocks. -/
theorem packetIncidenceOccurrence_val (z : List Bool) (hz : ValidPermutationTriple z)
    (c : TargetChart (inputDimension z)) (j : Fin 3) (i : Fin (inputWordLength j z)) :
    let words := schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz)
    (occurrenceIndexEquiv words
      (packetIncidenceOccurrence words j (finCongr (packetIncidenceWord_length z hz j) i))).val =
      chartPacketWordOffset j (chartSourcePacket z c) + i.val := by
  let words := schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz)
  have h₀ : inputWordLength 0 z = words.first.length := packetIncidenceWord_length z hz 0
  have h₁ : inputWordLength 1 z = words.second.length := packetIncidenceWord_length z hz 1
  fin_cases j
  · change i.val = 0 + i.val
    omega
  · have hoff : chartPacketWordOffset 1 (chartSourcePacket z c) = inputWordLength 0 z := by
      unfold chartPacketWordOffset chartSourcePacket
      rw [ite_eq_right (by decide), ite_eq_left rfl, pairFst_pair]
    change words.first.length + i.val = chartPacketWordOffset 1 (chartSourcePacket z c) + i.val
    rw [hoff, h₀]
  · have hoff : chartPacketWordOffset 2 (chartSourcePacket z c) =
        inputWordLength 0 z + inputWordLength 1 z := by
      unfold chartPacketWordOffset chartSourcePacket
      rw [ite_eq_right (by decide), ite_eq_right (by decide), pairFst_pair]
    change words.first.length + (words.second.length + i.val) =
      chartPacketWordOffset 2 (chartSourcePacket z c) + i.val
    rw [hoff, h₀, h₁, Nat.add_assoc]

/-- After transporting a chart direction, the radial and angular positions still have the same
index. -/
theorem packetIncidenceSource_rotations (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z))
    (j : Fin 3) (i : Fin (inputWordLength j z)) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let words := schubertWords u v w
    let hb := (inputIsBalanced_iff z hz).mp balanced
    let e := occurrenceIndexEquiv words
      (packetIncidenceOccurrence words j (finCongr (packetIncidenceWord_length z hz j) i))
    let index := finCongr (schubertWords_dimension u v w hb)
    (chartFactorPositions z hz balanced c j i).1 = index (sourceIndexEquiv words (.inl e)) ∧
    (chartFactorPositions z hz balanced c j i).2 = index (sourceIndexEquiv words (.inr
      (.inl e))) := by
  dsimp only
  have h := packetIncidenceOccurrence_val z hz c j i
  have hsize := schubertWords_size (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp balanced)
  constructor <;> apply Fin.ext
  · change chartPacketWordOffset j (chartSourcePacket z c) + i.val =
      (occurrenceIndexEquiv _ (packetIncidenceOccurrence _ j
        (finCongr (packetIncidenceWord_length z hz j) i))).val
    exact h.symm
  · change inputDimension z * (inputDimension z - 1) +
      (chartPacketWordOffset j (chartSourcePacket z c) + i.val) = _
    rw [← hsize, ← h]
    rfl

/-- Both terminal coordinate blocks are preserved by the increasing source identification. -/
theorem packetIncidenceSource_terminal (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (second : Bool) (i : Fin
      (inputDimension z)) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let words := schubertWords u v w
    let hb := (inputIsBalanced_iff z hz).mp balanced
    chartPacketTerminalPosition (inputDimension z) hn second i =
      finCongr (schubertWords_dimension u v w hb)
        (sourceIndexEquiv words (.inr (.inr (if second then .inr i else .inl i)))) := by
  let n := inputDimension z
  let words := schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz)
  have hsize : words.size = n * (n - 1) := schubertWords_size _ _ _ ((inputIsBalanced_iff z
    hz).mp balanced)
  apply Fin.ext
  cases second
  · change 2 * (n * (n - 1)) + 0 + i.val = words.size + (words.size + i.val)
    rw [hsize]
    omega
  · change 2 * (n * (n - 1)) + n + i.val = words.size + (words.size + (n + i.val))
    rw [hsize]
    omega

end Sandwich
