import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryCanonical
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryDigits

/-! # Directory predicates for canonical sparse query records -/

namespace PolynomialSystems

/-- Two numeric slots respect canonical order when the later one is padding or has a greater
coordinate. -/
def sparseTernaryDigitBefore (left right : ℕ) : Prop :=
  right = 0 ∨ left ≠ 0 ∧ (left - 1) / 2 < (right - 1) / 2

private theorem sparseTernarySlotDigit_some_ne_zero {m : ℕ} (i : Fin m) (flag : Bool) :
    sparseTernarySlotDigit (some (i, flag)) ≠ 0 := by
  change 1 + 2 * i.val + flag.toNat ≠ 0
  omega

private theorem sparseTernarySlotDigit_coordinate {m : ℕ} (i : Fin m) (flag : Bool) :
    (sparseTernarySlotDigit (some (i, flag)) - 1) / 2 = i.val := by
  change (1 + 2 * i.val + flag.toNat - 1) / 2 = i.val
  have h : flag.toNat ≤ 1 := by cases flag <;> decide
  omega

private theorem sparseTernarySlotDigit_exponent {m : ℕ} (i : Fin m) (flag : Bool) :
    (sparseTernarySlotDigit (some (i, flag)) - 1) % 2 = flag.toNat := by
  change (1 + 2 * i.val + flag.toNat - 1) % 2 = flag.toNat
  have h : flag.toNat ≤ 1 := by cases flag <;> decide
  omega

/-- Distinct sparse query slots have distinct numerical digits. -/
theorem sparseTernarySlotDigit_injective (m : ℕ) : Function.Injective (@sparseTernarySlotDigit
    m) := by
  rintro (_ | ⟨i, flag⟩) (_ | ⟨j, flag'⟩) he
  · rfl
  · exact False.elim (sparseTernarySlotDigit_some_ne_zero j flag' he.symm)
  · exact False.elim (sparseTernarySlotDigit_some_ne_zero i flag he)
  · have hc : i.val = j.val := (sparseTernarySlotDigit_coordinate i flag).symm.trans
      ((congrArg (fun n : ℕ => (n - 1) / 2) he).trans (sparseTernarySlotDigit_coordinate j flag'))
    have hf : flag.toNat = flag'.toNat := (sparseTernarySlotDigit_exponent i flag).symm.trans
      ((congrArg (fun n : ℕ => (n - 1) % 2) he).trans (sparseTernarySlotDigit_exponent j flag'))
    have hflag : flag = flag' := by cases flag <;> cases flag' <;> simp_all
    rw [Fin.ext hc, hflag]

/-- The digit ordering agrees with the slot ordering under sparse slot encoding. -/
theorem sparseTernaryDigitBefore_iff_slot {m : ℕ} (a b : TernaryQuerySlot m) :
    sparseTernaryDigitBefore (sparseTernarySlotDigit a) (sparseTernarySlotDigit b) ↔
      sparseTernarySlotBefore a b := by
  rcases a with _ | ⟨i, flag⟩ <;> rcases b with _ | ⟨j, flag'⟩
  · simp [sparseTernaryDigitBefore, sparseTernarySlotBefore, sparseTernarySlotDigit]
  · simp [sparseTernaryDigitBefore, sparseTernarySlotBefore, sparseTernarySlotDigit_some_ne_zero,
      show @sparseTernarySlotDigit m none = 0 from rfl]
  · simp [sparseTernaryDigitBefore, sparseTernarySlotBefore, sparseTernarySlotDigit]
  · simp [sparseTernaryDigitBefore, sparseTernarySlotBefore, sparseTernarySlotDigit_some_ne_zero,
      sparseTernarySlotDigit_coordinate]

/-- The numeric record is in canonical order. The outer bank supplies the bounded address. -/
def sparseTernaryRecordCanonical (m count address : ℕ) : Prop :=
  ∀ i < count, ∀ j < count, ¬i < j ∨ sparseTernaryDigitBefore
    (sparseTernaryNumericDigit m count address i) (sparseTernaryNumericDigit m count address j)

/-- A literal occurs in the record when some short slot stores its designated digit. -/
def sparseTernaryRecordLiteral (m count address coordinate : ℕ) (flag : Bool) : Prop :=
  ∃ k < count, sparseTernaryNumericDigit m count address k = 1 + 2 * coordinate + flag.toNat

/-- A record passes the numeric canonicality test exactly when its decoded slot sequence is
canonical. -/
theorem sparseTernaryRecordCanonical_iff {m count : ℕ}
    (a : Fin (sparseTernaryQueryOrdinal m count).size) :
    sparseTernaryRecordCanonical m count a.val ↔
      SparseTernaryCanonical ((sparseTernaryQueryOrdinal m count).index.symm a) := by
  let w := (sparseTernaryQueryOrdinal m count).index.symm a
  change sparseTernaryRecordCanonical m count a.val ↔ SparseTernaryCanonical w
  rw [sparseTernaryCanonical_iff_slots]
  constructor
  · intro h i j hij
    have hs := h i.val i.isLt j.val j.isLt
    rcases hs with hnot | hbefore
    · exact False.elim (hnot hij)
    · rw [sparseTernaryNumericDigit_decode a i, sparseTernaryNumericDigit_decode a j,
        sparseTernaryDigitBefore_iff_slot] at hbefore
      exact hbefore
  · intro h i hi j hj
    by_cases hlt : i < j
    · right
      rw [sparseTernaryNumericDigit_decode a ⟨i, hi⟩, sparseTernaryNumericDigit_decode a ⟨j, hj⟩,
        sparseTernaryDigitBefore_iff_slot]
      exact h ⟨i, hi⟩ ⟨j, hj⟩ hlt
    · exact Or.inl hlt

/-- The numeric literal test is equivalent to membership of the coordinate and flag in the decoded
record. -/
theorem sparseTernaryRecordLiteral_iff {m count : ℕ}
    (a : Fin (sparseTernaryQueryOrdinal m count).size) (i : Fin m) (flag : Bool) :
    sparseTernaryRecordLiteral m count a.val i.val flag ↔
      some (i, flag) ∈ List.ofFn ((sparseTernaryQueryOrdinal m count).index.symm a) := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨⟨k, hk⟩, sparseTernarySlotDigit_injective m ?_⟩
    rw [← sparseTernaryNumericDigit_decode a ⟨k, hk⟩]
    exact he
  · rintro ⟨k, hk⟩
    refine ⟨k.val, k.isLt, ?_⟩
    rw [sparseTernaryNumericDigit_decode a k, hk]
    rfl

/-- The live record with the two prescribed flag bits is exactly the canonical address. -/
theorem sparseTernaryRecord_eq_encode {m count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) (a : Fin (sparseTernaryQueryOrdinal m count).size) :
    sparseTernaryRecordCanonical m count a.val ∧
      (∀ i : Fin m, ∀ flag : Bool,
        sparseTernaryRecordLiteral m count a.val i.val flag ↔ e i ≠ 0 ∧ decide (e i = 2) = flag) ↔
      a = (sparseTernaryQueryOrdinal m count).index (sparseTernaryQueryEncode e h) := by
  let o := sparseTernaryQueryOrdinal m count
  constructor
  · rintro ⟨hLive, hBits⟩
    have hCanonical := (sparseTernaryRecordCanonical_iff a).mp hLive
    have hm (i : Fin m) (flag : Bool) :
        some (i, flag) ∈ List.ofFn (o.index.symm a) ↔ e i ≠ 0 ∧ decide (e i = 2) = flag :=
      (sparseTernaryRecordLiteral_iff a i flag).symm.trans (hBits i flag)
    have he := sparseTernaryCanonical_eq_encode e h (o.index.symm a) hCanonical hm
    exact (o.index.apply_symm_apply a).symm.trans (congrArg o.index he)
  · rintro rfl
    refine ⟨(sparseTernaryRecordCanonical_iff _).mpr ?_, fun i flag => ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact sparseTernaryCanonical_encode e h
    · rw [sparseTernaryRecordLiteral_iff, Equiv.symm_apply_apply,
        ofFn_sparseTernaryQueryEncode, sparseTernaryPadded_mem]

end PolynomialSystems

namespace RelativizedClasses

open Complexity Encodings PolynomialSystems

/-- Canonicality of a sparse query address is decidable in polynomial time given the compact
alphabet, count and address. -/
theorem sparseTernaryRecordCanonical_fpPred {m count address : List Bool → ℕ}
    (hm : DirectoryNat m) (hc : UnaryFn count) (ha : DirectoryNat address) :
    FPPred (fun x => sparseTernaryRecordCanonical (m x) (count x) (address x)) := by
  let base := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  let first := sparseTernaryNumericDigit_directory (hm.comp base) hc.lift.lift
    (ha.comp base) UnaryFn.index.lift
  let second := sparseTernaryNumericDigit_directory (hm.comp base) hc.lift.lift
    (ha.comp base) UnaryFn.index
  let zero := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let increasing := ((first.sub one).div two).lt ((second.sub one).div two)
  let inOrder := (second.eq zero).or ((first.eq zero).not.and increasing)
  let pairTest := (FPPred.lt UnaryFn.index.lift UnaryFn.index).not.or inOrder
  refine (FPPred.forall_lt hc (FPPred.forall_lt hc.lift pairTest)).of_iff fun x => ?_
  simp only [sparseTernaryRecordCanonical, sparseTernaryDigitBefore, pairFst_pair, pairSnd_pair,
    List.length_replicate, Function.comp_apply]

/-- Membership of a coordinate and exponent flag in a sparse query address is decidable in
polynomial time. -/
theorem sparseTernaryRecordLiteral_fpPred {m count address coordinate : List Bool → ℕ}
    (hm : DirectoryNat m) (hc : UnaryFn count) (ha : DirectoryNat address)
    (hi : DirectoryNat coordinate) (flag : Bool) :
    FPPred (fun x => sparseTernaryRecordLiteral (m x) (count x) (address x) (coordinate x)
      flag) := by
  let digit := sparseTernaryNumericDigit_directory (hm.comp pairFst_mem_FP) hc.lift
    (ha.comp pairFst_mem_FP) UnaryFn.index
  let literal := ((DirectoryNat.constant 1).add
    ((DirectoryNat.constant 2).mul (hi.comp pairFst_mem_FP))).add (.constant flag.toNat)
  refine (FPPred.exists_lt hc (digit.eq literal)).of_iff fun x => ?_
  simp only [sparseTernaryRecordLiteral, pairFst_pair, pairSnd_pair, List.length_replicate]

end RelativizedClasses
