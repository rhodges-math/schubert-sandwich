import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.Encodings.Parse
import Complexitylib.Mathlib.NatBits

/-! # Finite changes to a polynomial witness count

A fixed finite table can override a witness verifier. Its exceptional inputs
accept the binary integers below the recorded count, and all shorter witness
formats have unique zero padding.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped BigOperators Classical

private def countTableBits (width value : ℕ) : Fin width → Bool :=
  fun i => (Nat.toBitsLE width value)[i.val]'(by rw [Nat.length_toBitsLE]; exact i.isLt)

private theorem countTableBits_ofFn (width value : ℕ) :
    List.ofFn (countTableBits width value) = Nat.toBitsLE width value := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, Nat.length_toBitsLE]
  · intro i hi hj
    simp only [List.getElem_ofFn, countTableBits]

private def countTableBits_equiv (width count : ℕ) (hc : count ≤ 2 ^ width) :
    {bits : Fin width → Bool // binValLE (List.ofFn bits) < count} ≃ Fin count where
  toFun bits := ⟨_, bits.property⟩
  invFun index := ⟨countTableBits width index.val, by
    rw [countTableBits_ofFn, binValLE_eq_fromBitsLE,
      Nat.fromBitsLE_toBitsLE (index.isLt.trans_le hc)]
    exact index.isLt⟩
  left_inv bits := by
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn (countTableBits width (binValLE (List.ofFn bits.val))) = _
    rw [countTableBits_ofFn, binValLE_eq_fromBitsLE]
    simpa only [List.length_ofFn] using Nat.toBitsLE_fromBitsLE (List.ofFn bits.val)
  right_inv index := by
    apply Fin.ext
    change binValLE (List.ofFn (countTableBits width index.val)) = _
    rw [countTableBits_ofFn, binValLE_eq_fromBitsLE,
      Nat.fromBitsLE_toBitsLE (index.isLt.trans_le hc)]

/-- At a fixed width, accepting the integers below a representable count yields that count. -/
theorem witnessCount_eq_of_binary_threshold (verifier : Language) (width count : ℕ)
    (input : List Bool) (hc : count ≤ 2 ^ width)
    (haccept : ∀ bits : Fin width → Bool,
      pair input (List.ofFn bits) ∈ verifier ↔ binValLE (List.ofFn bits) < count) :
    witnessCount verifier width input = count := by
  calc
    _ = Fintype.card {bits : Fin width → Bool // binValLE (List.ofFn bits) < count} := by
      rw [witnessCount, Fintype.card_subtype]
      congr 1
      apply Finset.filter_congr
      intro bits _
      exact haccept bits
    _ = Fintype.card (Fin count) := Fintype.card_congr (countTableBits_equiv width count hc)
    _ = count := Fintype.card_fin count

private theorem fpPred_list_exists {α : Type*} (entries : List α) (p : α → List Bool → Prop)
    (h : ∀ a ∈ entries, FPPred (p a)) :
    FPPred fun code => ∃ a ∈ entries, p a code := by
  induction entries with
  | nil =>
      exact (FPPred.const False).of_iff (fun _ => by simp)
  | cons entry rest ih =>
      have hrest : ∀ a ∈ rest, FPPred (p a) := fun a ha => h a (List.mem_cons_of_mem _ ha)
      exact ((h entry (List.mem_cons_self ..)).or (ih hrest)).of_iff fun code => by
        constructor
        · rintro (he | ⟨a, ha, hp⟩)
          · exact ⟨entry, List.mem_cons_self .., he⟩
          · exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩
        · rintro ⟨a, ha, hp⟩
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl hp
          · exact Or.inr ⟨a, ha, hp⟩

private theorem fpPred_finite_input {input : List Bool → List Bool} (h : input ∈ FP)
    (exceptions : Finset (List Bool)) :
    FPPred fun code => input code ∈ exceptions := by
  refine (fpPred_list_exists exceptions.toList (fun a code => input code = a)
    (fun a _ => LinearProgramming.FPPred.eqString h (constFn_mem_FP a))).of_iff fun code => ?_
  simp

private def tablePairs (exceptions : Finset (List Bool)) (value : List Bool → ℕ)
    (width : ℕ) : Finset (List Bool) :=
  exceptions.biUnion fun input =>
    ((Finset.univ : Finset (Fin width → Bool)).filter
      fun bits => binValLE (List.ofFn bits) < value input).image
        fun bits => pair input (List.ofFn bits)

private def finiteTableVerifier (exceptions : Finset (List Bool)) (value : List Bool → ℕ)
    (width : ℕ) (verifier : Language) : Language :=
  {code | code ∈ tablePairs exceptions value width ∨
    (pairFst code ∉ exceptions ∧ code ∈ verifier)}

private theorem finiteTableVerifier_mem_P (exceptions : Finset (List Bool))
    (value : List Bool → ℕ) (width : ℕ) {verifier : Language} (h : verifier ∈ P) :
    finiteTableVerifier exceptions value width verifier ∈ P := by
  have htable := fpPred_finite_input id_mem_FP (tablePairs exceptions value width)
  have hother := (fpPred_finite_input pairFst_mem_FP exceptions).not.and (fpPred_of_mem_P h)
  exact mem_P_of_fpPred (htable.or hother)

private theorem pair_mem_tablePairs (exceptions : Finset (List Bool))
    (value : List Bool → ℕ) (width : ℕ) (input bits : List Bool) :
    pair input bits ∈ tablePairs exceptions value width ↔
      input ∈ exceptions ∧ bits.length = width ∧ binValLE bits < value input := by
  simp only [tablePairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨prior, hp, other, hother, hpair⟩
    have hi := congrArg pairFst hpair
    have hb := congrArg pairSnd hpair
    rw [pairFst_pair, pairFst_pair] at hi
    rw [pairSnd_pair, pairSnd_pair] at hb
    subst prior
    rw [← hb, List.length_ofFn]
    exact ⟨hp, rfl, hother⟩
  · rintro ⟨hp, hw, hb⟩
    let ws (i : Fin width) := bits[i.val]'(by rw [hw]; exact i.isLt)
    have hws : List.ofFn ws = bits := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hw.symm
      · intro i hi hj
        simp only [List.getElem_ofFn, ws]
    exact ⟨input, hp, ws, by rwa [hws], by rw [hws]⟩

/-- Exact counts may be prescribed on finitely many exceptions to a polynomial verifier. -/
theorem mem_SharpP_of_finite_count_table {value : List Bool → ℕ} {length : List Bool → ℕ}
    (hlength : UnaryFn length) {verifier : Language} (hverifier : verifier ∈ P)
    (exceptions : Finset (List Bool))
    (hcount : ∀ input ∉ exceptions, value input = witnessCount verifier (length input) input) :
    value ∈ SharpP := by
  let tableWidth := ∑ input ∈ exceptions, value input
  let chosenWidth input := if input ∈ exceptions then tableWidth else length input
  have hwidth : UnaryFn chosenWidth :=
    UnaryFn.ite (fpPred_finite_input id_mem_FP exceptions) (UnaryFn.const tableWidth) hlength
  refine mem_SharpP_of_unary_length hwidth
    (finiteTableVerifier_mem_P exceptions value tableWidth hverifier) ?_
  intro input
  by_cases hinput : input ∈ exceptions
  · simp only [chosenWidth, ite_eq_left hinput]
    symm
    apply witnessCount_eq_of_binary_threshold
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hinput).trans Nat.lt_two_pow_self.le
    · intro bits
      simp only [finiteTableVerifier, Set.mem_ofPred_eq, pair_mem_tablePairs, pairFst_pair,
        List.length_ofFn, hinput, not_true_eq_false, false_and, or_false, true_and]
  · simp only [chosenWidth, ite_eq_right hinput]
    rw [hcount input hinput]
    unfold witnessCount
    congr 1
    apply Finset.filter_congr
    intro bits _
    simp only [finiteTableVerifier, Set.mem_ofPred_eq, pair_mem_tablePairs, pairFst_pair,
      hinput, false_and, false_or, not_false_eq_true, true_and]

end RelativizedClasses
