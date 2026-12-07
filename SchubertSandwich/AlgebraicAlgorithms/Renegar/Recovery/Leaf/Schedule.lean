import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleKeys
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleWorker

/-! # Uniform and exact initialization of the balanced sign-table tree -/

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def recoveryLeafArguments (q slots m D leaf wordStart : ℕ) (read : ℕ → Bool)
    (i : Fin (recoveryLeafWorker q slots).literalCount) : Bool :=
  (recoveryLeafInputGate q m D leaf wordStart i.val).eval read

private theorem recoveryLeafSchedule_packet {source : LayerSchedule} {q D levels slots m
    wordStart : ℕ}
    (input : Fin source.literalCount → Bool) (leaf : Fin (2 ^ levels)) (bit : Fin
      (recoveryLeafPacketWidth slots)) :
    let C := recoveryLeafWorker q slots
    let S := recoveryLeafSchedule source q D levels slots m wordStart
    let args := recoveryLeafArguments q slots m D leaf.val wordStart (source.contents input
      source.depth)
    S.contents input S.depth (leaf.val * recoveryLeafPacketWidth slots + bit.val) =
      C.contents args C.depth bit.val := by
  intro C S args
  let B := C.replicate (2 ^ levels)
  let gate := recoveryLeafBankGate q slots m D wordStart
  let A := source.routeInto (B.carryAlong source.width) (B.carryRoute gate AddressedGate.copy)
  let hold := fun i : Fin source.width => source.contents input source.depth i.val
  let loaded := fun i : Fin B.literalCount => (gate i.val).eval (source.contents input source.depth)
  let inputs := fun (j : Fin (2 ^ levels)) => recoveryLeafArguments q slots m D j.val wordStart
    (source.contents input source.depth)
  have hLoaded : loaded = C.packBlocks inputs := by
    funext wire
    obtain ⟨j, b, hw⟩ := exists_block_address (show Fin (2 ^ levels * C.width) from wire)
    change (recoveryLeafInputGate q m D (wire.val / C.width) wordStart (wire.val % C.width)).eval
      (source.contents input source.depth) = C.packBlocks inputs wire
    simp only [LayerSchedule.packBlocks, hw, block_address_div j b, block_address_mod j b]
    by_cases hb : b.val < C.literalCount
    · rw [dite_eq_left hb]
      rfl
    · rw [dite_eq_right hb]
      have hLarge : ¬ b.val < matrixBitWidth q + 2 ^ q * 2 ^ q := by
        intro h
        exact hb (h.trans_le (Nat.le_add_right _ _))
      have hMat : ¬ b.val < matrixBitWidth q := fun h => hLarge (h.trans_le (Nat.le_add_right _ _))
      have hPayload : ¬ b.val - (matrixBitWidth q + 2 ^ q * 2 ^ q) < 2 ^ q * 3 := by
        change ¬ b.val < matrixBitWidth q + 2 ^ q * 2 ^ q + 2 ^ q * 3 at hb
        omega
      simp only [recoveryLeafInputGate, hMat, hLarge, hPayload, ite_false, AddressedGate.eval]
  let pos := bit.castLE C.resultCount_le
  let wire : Fin (2 ^ levels * recoveryLeafPacketWidth slots) :=
    ⟨leaf.val * recoveryLeafPacketWidth slots + bit.val, block_address_lt leaf bit⟩
  let address := leaf.val * C.width + pos.val
  calc
    _ = (recoveryLeafBankGather q slots wire.val).eval (A.contents input A.depth) :=
      sturmPackedOutput_read A (2 ^ levels * recoveryLeafPacketWidth slots) B.width source.width
        (recoveryLeafBankGather q slots) input wire
    _ = A.contents input A.depth address := by
      change (AddressedGate.copy (wire.val / recoveryLeafPacketWidth slots * C.width +
        wire.val % recoveryLeafPacketWidth slots)).eval (A.contents input A.depth) = _
      simp only [wire, block_address_div leaf bit, block_address_mod leaf bit, AddressedGate.eval,
        address, pos, Fin.val_castLE]
    _ = (B.carryAlong source.width).contents (B.carryInputs loaded hold) B.depth address :=
      congrFun (LayerSchedule.routeCarryAlong_contents source B source.width gate AddressedGate.copy
        input) address
    _ = B.contents loaded B.depth address := B.carryAlong_core loaded hold (block_address_lt
      leaf pos)
    _ = _ := by
      rw [hLoaded]
      exact C.replicate_contents inputs C.depth leaf pos

private theorem recoveryLeafArguments_counts {R : Type*} [CommRing R] {q D slots m wordStart t : ℕ}
    (f : R →+* ℝ) (p : R[X]) (tests : Fin m → R[X]) (leaf : ℕ) (read : ℕ → Bool)
    (h : 3 ≤ 2 ^ q) (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (hWords : ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)), read (wordStart + (j.val * 2 ^ q +
      bit.val)) =
      modularBit (sturmSparseMomentWords (D := D) f p tests q t j) bit) :
    let s := fun x : (p.map f).roots.toFinset => recoveryLeafSampleSign f tests leaf x.val
    let src := signCramerInputs (integerMatrixWord h recoveryLeafQueryMatrix) (paddedSignMoments
      (recoveryLeafCounts s))
    recoveryLeafArguments q slots m D leaf wordStart read =
      flaggedPayloadInputs src ((bitSource 3).packBlocks recoveryLeafPayload) := by
  intro s src
  apply recoveryLeafInputGate_eq h read (recoveryLeafCounts s)
  intro power bit
  obtain ⟨j, hj, hWord⟩ := recoveryLeafWord_eq_counts f p tests q hSize leaf power
  rw [← hj, hWords j bit, hWord]

/-- Each leaf's patterns agree bit for bit with its sorted exact sign table. -/
theorem recoveryLeafSchedule_pattern {R : Type*} [CommRing R]
    {source : LayerSchedule} {q D levels slots m wordStart t bound : ℕ}
    (input : Fin source.literalCount → Bool) (f : R →+* ℝ) (p : R[X]) (tests : Fin m → R[X])
    (h : 3 + 1 ≤ 2 ^ q) (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (hRoots : (p.map f).roots.toFinset.card ≤ 2 ^ bound) (hBits : (3 + bound) * 3 + 1 < 2 ^ q)
    (hWords : ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)),
      source.contents input source.depth (wordStart + (j.val * 2 ^ q + bit.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) bit)
    (leaf : Fin (2 ^ levels)) (rank : Fin slots) (bit : Fin 3) :
    let S := recoveryLeafSchedule source q D levels slots m wordStart
    let s := fun x : (p.map f).roots.toFinset => recoveryLeafSampleSign f tests leaf.val x.val
    S.contents input S.depth (leaf.val * recoveryLeafPacketWidth slots + (rank.val * 3 + bit.val)) =
      recoveryLeafTablePatternBit s rank.val bit := by
  intro S s
  let wire : Fin (slots * 3) := ⟨rank.val * 3 + bit.val, block_address_lt rank bit⟩
  let hm := (Nat.le_succ 3).trans h
  have hh := recoveryLeafArguments_counts (slots := slots) f p tests leaf.val
    (source.contents input source.depth) hm hSize hWords
  have hC : Fintype.card ↥((p.map f).roots.toFinset) ≤ 2 ^ bound :=
    (Fintype.card_coe ((p.map f).roots.toFinset)).trans_le hRoots
  have hFlags := recoveryLeafCramerFlags_exact h hC hBits s (recoveryLeafCounts s) (fun _ => rfl)
  exact (recoveryLeafSchedule_packet (q := q) (D := D) (slots := slots) (m := m) (wordStart
    := wordStart)
    input leaf (wire.castLE (Nat.le_add_right _ _))).trans
    (by
      change (recoveryLeafWorker q slots).contents
        (recoveryLeafArguments q slots m D leaf.val wordStart (source.contents input source.depth))
        (recoveryLeafWorker q slots).depth (rank.val * 3 + bit.val) = _
      rw [hh]
      exact recoveryLeafWorker_pattern hm s _ hFlags rank bit)

/-- Each leaf's queries are the low consecutive powers, with the same active prefix. -/
theorem recoveryLeafSchedule_query {R : Type*} [CommRing R]
    {source : LayerSchedule} {q D levels slots m wordStart t bound : ℕ}
    (input : Fin source.literalCount → Bool) (f : R →+* ℝ) (p : R[X]) (tests : Fin m → R[X])
    (h : 3 + 1 ≤ 2 ^ q) (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (hRoots : (p.map f).roots.toFinset.card ≤ 2 ^ bound) (hBits : (3 + bound) * 3 + 1 < 2 ^ q)
    (hWords : ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)),
      source.contents input source.depth (wordStart + (j.val * 2 ^ q + bit.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) bit)
    (leaf : Fin (2 ^ levels)) (rank : Fin slots) (bit : Fin 3) :
    let S := recoveryLeafSchedule source q D levels slots m wordStart
    let s := fun x : (p.map f).roots.toFinset => recoveryLeafSampleSign f tests leaf.val x.val
    S.contents input S.depth (leaf.val * recoveryLeafPacketWidth slots + (slots * 3 + (rank.val *
      3 + bit.val))) =
      recoveryLeafTableQueryBit s rank.val bit := by
  intro S s
  let wire : Fin (recoveryLeafPacketWidth slots) :=
    ⟨slots * 3 + (rank.val * 3 + bit.val), Nat.add_lt_add_left (block_address_lt rank bit) _⟩
  let hm := (Nat.le_succ 3).trans h
  have hh := recoveryLeafArguments_counts (slots := slots) f p tests leaf.val
    (source.contents input source.depth) hm hSize hWords
  have hC : Fintype.card ↥((p.map f).roots.toFinset) ≤ 2 ^ bound :=
    (Fintype.card_coe ((p.map f).roots.toFinset)).trans_le hRoots
  have hFlags := recoveryLeafCramerFlags_exact h hC hBits s (recoveryLeafCounts s) (fun _ => rfl)
  exact (recoveryLeafSchedule_packet (q := q) (D := D) (slots := slots) (m := m) (wordStart
    := wordStart)
    input leaf wire).trans
    (by
      change (recoveryLeafWorker q slots).contents
        (recoveryLeafArguments q slots m D leaf.val wordStart (source.contents input source.depth))
        (recoveryLeafWorker q slots).depth (slots * 3 + (rank.val * 3 + bit.val)) = _
      rw [hh]
      exact recoveryLeafWorker_query hm s _ hFlags rank bit)

end RelativizedClasses
