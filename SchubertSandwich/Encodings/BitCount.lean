import SchubertSandwich.Encodings.NaturalBits

/-! # Counting set bits in polynomial time -/

namespace Encodings

open Complexity

private theorem countTrue_range (bits : List Bool) :
    (List.range bits.length).countP (fun i => bits.getD i false) = bits.count true := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have hsum := congrArg (fun n => n + if bit then 1 else 0) ih
    cases bit <;> simpa [Function.comp_def, List.count_cons] using hsum

/-- The count of true bits is the cardinality of its true index set. -/
theorem countTrue_eq_card (bits : List Bool) :
    ((Finset.range bits.length).filter (fun i => bits[i]?.getD false = true)).card =
      bits.count true := by
  have h := (List.nodup_range (n := bits.length)).card_eq_countP
    (P := fun i => bits.getD i false = true)
  rw [List.toFinset_range] at h
  simp only [← List.getD_eq_getElem?_getD]
  rw [h]
  simpa only [List.getD_eq_getElem?_getD, Bool.decide_eq_true] using countTrue_range bits

/-- Counting true bits of an effective bitstring is polynomial-time in unary. -/
theorem countTrue_unary {bits : List Bool → List Bool} (hbits : bits ∈ FP) :
    UnaryFn fun z => (bits z).count true := by
  have hbit := FPPred.getBit (mem_FP_comp pairFst_mem_FP hbits) UnaryFn.index
  apply ((UnaryFn.length hbits).count hbit).of_eq
  intro z
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  exact countTrue_eq_card (bits z)

end Encodings
