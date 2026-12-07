import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleInputs

/-! # A recovered leaf uses the realized signs and the consecutive low powers -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev CramerOperandBits (q : ℕ) := Fin (signCramerSource q).literalCount → Bool

/-- A live pattern carries its positive and zero flags after the presence bit. -/
def recoveryLeafPatternCode (s : SignType) (bit : Fin 3) : Bool :=
  if bit.val = 0 then true else recoverySignCode s ⟨bit.val - 1, by have h := bit.isLt; omega⟩

/-- A live query carries its first- and second-power flags after the presence bit. -/
def recoveryLeafQueryCode (e : Fin 3) (bit : Fin 3) : Bool :=
  if bit.val = 0 then true else recoveryExponentCode e ⟨bit.val - 1, by have h := bit.isLt; omega⟩

private theorem recoveryLeafCandidateBit_code (j bit : Fin 3) :
    recoveryLeafCandidateBit j.val bit.val = recoveryLeafPatternCode (ternarySign j) bit := by
  fin_cases j <;> fin_cases bit <;> decide

private theorem recoveryLeafQueryCode_bit (rank bit : Fin 3) :
    recoveryLeafQueryCode rank bit = decide (bit.val = 0 ∨ rank.val = bit.val) := by
  fin_cases rank <;> fin_cases bit <;> decide

/-- Exact rows include an all-false inactive tail. -/
noncomputable def recoveryLeafTablePatternBit {X : Type*} (s : X → SignType)
    (rank : ℕ) (bit : Fin 3) : Bool :=
  let T := recoveryLeafTable s
  if h : rank < T.size then recoveryLeafPatternCode (T.pattern ⟨rank, h⟩ 0) bit else false

/-- Read an encoded retained query at a valid leaf rank, or false at padding. -/
noncomputable def recoveryLeafTableQueryBit {X : Type*} (s : X → SignType)
    (rank : ℕ) (bit : Fin 3) : Bool :=
  let T := recoveryLeafTable s
  if h : rank < T.size then recoveryLeafQueryCode (T.query ⟨rank, h⟩ 0) bit else false

/-- For exact leaf moments within the word bounds, the Cramer flags give precisely the occupied sign
columns. -/
theorem recoveryLeafCramerFlags_exact {X : Type*} [Fintype X] {q bound : ℕ}
    (h : 3 + 1 ≤ 2 ^ q) (hsize : Fintype.card X ≤ 2 ^ bound)
    (hbits : (3 + bound) * 3 + 1 < 2 ^ q) (s : X → SignType) (b : Fin 3 → ℤ)
    (hb : ∀ power, b power = ∑ x, (signedInteger (s x)) ^ power.val) :
    let src : CramerOperandBits q := signCramerInputs (integerMatrixWord ((Nat.le_succ 3).trans h)
      recoveryLeafQueryMatrix) (paddedSignMoments b)
    (signCramerFlags q 3).circuit.eval src = paddedIndexFlags (recoveryLeafMask s) := by
  intro src
  let label := recoveryLeafSignIndex ∘ s
  have hCounts (power : Fin 3) : b power = ∑ x, recoveryLeafQueryMatrix power (label x) := by
    rw [hb]
    apply Finset.sum_congr rfl
    intro x _
    simp only [recoveryLeafQueryMatrix, integerTernaryQueryMatrix, Matrix.of_apply,
      Fintype.prod_unique,
      recoveryLeafPower, recoveryLeafPattern, label, Function.comp_apply,
        recoveryLeafSignIndex_spec]
  have hA := integerTernaryQueryMatrix_natAbs_le recoveryLeafPower recoveryLeafPattern
  have hFit := signCramerCountFits hsize hbits recoveryLeafQueryMatrix hA label b hCounts
  funext i
  exact signCramerFlags_fromCounts h recoveryLeafQueryMatrix recoveryLeafMatrix_unit label
    b hCounts hFit i

/-- Given the exact occupancy flags, the gathered leaf query bits agree with the corresponding
retained query bits. -/
theorem recoveryLeafGather_exact {X : Type*} {q : ℕ} (h : 3 ≤ 2 ^ q)
    (s : X → SignType) (src : CramerOperandBits q)
    (hFlags : (signCramerFlags q 3).circuit.eval src = paddedIndexFlags (recoveryLeafMask s))
    (rank : Fin (2 ^ q)) (bit : Fin 3) :
    let S := recoveryLeafGather q
    let args := flaggedPayloadInputs src ((bitSource 3).packBlocks recoveryLeafPayload)
    S.contents args S.depth (rank.val * 3 + bit.val) = recoveryLeafTablePatternBit s rank.val
      bit := by
  intro S args
  let keep := recoveryLeafMask s
  let T := recoveryLeafTable s
  let slot : Fin S.resultCount := ⟨rank.val * 3 + bit.val, block_address_lt rank bit⟩
  rw [← S.eval_eq_contents args slot]
  have result := flaggedPayloadGather_eval (S := signCramerFlags q 3) rfl src recoveryLeafPayload
    rank bit
  refine result.trans ?_
  rw [hFlags]
  change (((stableIndices (paddedIndexFlags keep))[rank.val]?).map (fun i => recoveryLeafPayload i
    bit)).getD false =
    recoveryLeafTablePatternBit s rank.val bit
  rw [stableIndices_paddedRead h keep]
  have hPayload : ((fun i => recoveryLeafPayload i bit) ∘ Fin.castLE h) =
      fun i => recoveryLeafCandidateBit i.val bit.val := rfl
  rw [hPayload]
  unfold recoveryLeafTablePatternBit
  by_cases hr : rank.val < (stableIndices keep).length
  · have ht : rank.val < T.size := hr
    let i : Fin (stableIndices keep).length := ⟨rank.val, hr⟩
    rw [List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some, dite_eq_left ht]
    have hi : (stableIndicesEquiv keep i).val = (stableIndices keep)[rank.val] := by
      have he := stableIndicesEquiv_val keep i (stableIndices keep)[rank.val]
      rw [List.getD_eq_getElem _ _ i.isLt] at he
      exact he
    have hp : (recoveryLeafTable s).pattern ⟨rank.val, ht⟩ 0 =
        ternarySign (stableIndicesEquiv keep i).val :=
      congrFun (recoveryLeafTable_pattern s i) 0
    rw [hp, hi]
    exact recoveryLeafCandidateBit_code _ bit
  · have ht : ¬ rank.val < T.size := hr
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hr), dite_eq_right ht]
    rfl

private theorem recoveryLeafTable_size_le {X : Type*} (s : X → SignType) :
    (recoveryLeafTable s).size ≤ 3 :=
  recoveryLeafMask_length_le s

private theorem recoveryLeafWorker_read {q slots : ℕ}
    (args : Fin (recoveryLeafWorker q slots).literalCount → Bool)
    (wire : Fin (recoveryLeafPacketWidth slots)) :
    let S := recoveryLeafWorker q slots
    S.contents args S.depth wire.val = (recoveryLeafPacketGate slots wire.val).eval
      ((recoveryLeafGather q).contents args (recoveryLeafGather q).depth) := by
  intro S
  dsimp only [S, recoveryLeafWorker]
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := wire)]

/-- The first half of a leaf packet lists the realized signs in negative, zero, positive order. -/
theorem recoveryLeafWorker_pattern {X : Type*} {q slots : ℕ} (h : 3 ≤ 2 ^ q)
    (s : X → SignType) (src : CramerOperandBits q)
    (hFlags : (signCramerFlags q 3).circuit.eval src = paddedIndexFlags (recoveryLeafMask s))
    (rank : Fin slots) (bit : Fin 3) :
    let S := recoveryLeafWorker q slots
    let args := flaggedPayloadInputs src ((bitSource 3).packBlocks recoveryLeafPayload)
    S.contents args S.depth (rank.val * 3 + bit.val) = recoveryLeafTablePatternBit s rank.val
      bit := by
  intro S args
  let wire : Fin (slots * 3) := ⟨rank.val * 3 + bit.val, block_address_lt rank bit⟩
  let pos := wire.castLE (Nat.le_add_right (slots * 3) (slots * 3))
  change S.contents args S.depth pos.val = _
  rw [recoveryLeafWorker_read (q := q) (slots := slots) args pos]
  have hFirst : ¬ slots * 3 ≤ wire.val := Nat.not_le_of_gt wire.isLt
  have hd : wire.val / 3 = rank.val := block_address_div rank bit
  simp only [recoveryLeafPacketGate, pos, Fin.val_castLE, hFirst, ite_false, hd]
  by_cases hr : rank.val < 3
  · rw [ite_eq_left hr, AddressedGate.eval]
    exact recoveryLeafGather_exact h s src hFlags ⟨rank.val, hr.trans_le h⟩ bit
  · rw [ite_eq_right hr, AddressedGate.eval, recoveryLeafTablePatternBit,
      dite_eq_right (fun ht => hr (ht.trans_le (recoveryLeafTable_size_le s)))]

/-- The second half of a leaf packet uses one low power for each realized sign. -/
theorem recoveryLeafWorker_query {X : Type*} {q slots : ℕ} (h : 3 ≤ 2 ^ q)
    (s : X → SignType) (src : CramerOperandBits q)
    (hFlags : (signCramerFlags q 3).circuit.eval src = paddedIndexFlags (recoveryLeafMask s))
    (rank : Fin slots) (bit : Fin 3) :
    let S := recoveryLeafWorker q slots
    let args := flaggedPayloadInputs src ((bitSource 3).packBlocks recoveryLeafPayload)
    S.contents args S.depth (slots * 3 + (rank.val * 3 + bit.val)) =
      recoveryLeafTableQueryBit s rank.val bit := by
  intro S args
  let wire : Fin (recoveryLeafPacketWidth slots) :=
    ⟨slots * 3 + (rank.val * 3 + bit.val), Nat.add_lt_add_left (block_address_lt rank bit) _⟩
  rw [recoveryLeafWorker_read (q := q) (slots := slots) args wire]
  have hFirst : slots * 3 ≤ wire.val := Nat.le_add_right _ _
  have hd : (wire.val - slots * 3) / 3 = rank.val := by
    change (slots * 3 + (rank.val * 3 + bit.val) - slots * 3) / 3 = rank.val
    rw [Nat.add_sub_cancel_left, block_address_div rank bit]
  have hm : (wire.val - slots * 3) % 3 = bit.val := by
    change (slots * 3 + (rank.val * 3 + bit.val) - slots * 3) % 3 = bit.val
    rw [Nat.add_sub_cancel_left, block_address_mod rank bit]
  change (recoveryLeafPacketGate slots wire.val).eval _ = _
  simp only [recoveryLeafPacketGate, hFirst, ite_true, hd, hm]
  unfold recoveryLeafTableQueryBit
  by_cases hr : rank.val < 3
  · rw [ite_eq_left hr]
    let k : Fin (2 ^ q) := ⟨rank.val, hr.trans_le h⟩
    have hActive := recoveryLeafGather_exact h s src hFlags k (0 : Fin 3)
    change (recoveryLeafGather q).contents args (recoveryLeafGather q).depth (rank.val * 3) =
      recoveryLeafTablePatternBit s rank.val 0 at hActive
    have hCode : (∀ ht : rank.val < (recoveryLeafTable s).size,
        (recoveryLeafTable s).query ⟨rank.val, ht⟩ 0 = (⟨rank.val, hr⟩ : Fin 3)) := by
      intro ht
      exact congrFun (recoveryLeafTable_query s ⟨rank.val, ht⟩) 0
    by_cases ht : rank.val < (recoveryLeafTable s).size
    · rw [dite_eq_left ht, hCode ht, recoveryLeafQueryCode_bit]
      by_cases hb : bit.val = 0 ∨ rank.val = bit.val
      · rw [ite_eq_left hb, AddressedGate.eval, hActive]
        simp only [hb, decide_true, recoveryLeafTablePatternBit, dite_eq_left ht,
          recoveryLeafPatternCode,
          Fin.val_zero, ite_true]
      · rw [ite_eq_right hb, AddressedGate.eval, decide_eq_false hb]
    · rw [dite_eq_right ht]
      by_cases hb : bit.val = 0 ∨ rank.val = bit.val
      · rw [ite_eq_left hb, AddressedGate.eval, hActive, recoveryLeafTablePatternBit,
        dite_eq_right ht]
      · rw [ite_eq_right hb, AddressedGate.eval]
  · rw [ite_eq_right hr, AddressedGate.eval,
      dite_eq_right (fun ht => hr (ht.trans_le (recoveryLeafTable_size_le s)))]

end RelativizedClasses
