import SchubertSandwich.Permanents.MatrixCNFCount
import SchubertSandwich.Permanents.MatrixCNFMatchingCode
import SchubertSandwich.Permanents.MatrixCNFWrite

/-! # The parsimonious polynomial-time reduction from matrix matchings to 3-CNF

The row and column formula is written on its true-entry variables and then normalized.
Invalid matrix wires return an unsatisfiable formula.
-/

namespace Permanents

open Complexity Complexity.SAT Encodings LinearProgramming

private instance (code : List Bool) : Decidable (MatrixCodeValid code) :=
  inferInstanceAs (Decidable (_ = _))

private theorem matrixHeader_split (code : List Bool)
    (h : positivePrefixLength code < code.length) :
    List.replicate (positivePrefixLength code) true ++
      false :: code.drop (positivePrefixLength code + 1) = code := by
  induction code with
  | nil => simp [positivePrefixLength] at h
  | cons b rest ih =>
    cases b
    · rfl
    · have hw : positivePrefixLength (true :: rest) = positivePrefixLength rest + 1 := rfl
      rw [hw]
      have hl : positivePrefixLength rest < rest.length := by
        rw [hw, List.length_cons] at h
        omega
      simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact congrArg (List.cons true) (ih hl)

private theorem matrixCode_decoded {code : List Bool} (h : MatrixCodeValid code) :
    matrixCode (matrixEntries code (matrixOrder code)) = code := by
  let n := matrixOrder code
  let tail := code.drop (n + 1)
  have hlen : code.length = n + 1 + n * n := h
  have ht : tail.length = n * n := by
    rw [List.length_drop, hlen, Nat.add_sub_cancel_left]
  have hlt : positivePrefixLength code < code.length := by
    change n < code.length
    omega
  have hbits : (List.ofFn fun k : Fin (n * n) =>
      let ij := finProdFinEquiv.symm k
      matrixEntries code n ij.1 ij.2) = tail := by
    apply List.ext_getElem
    · rw [List.length_ofFn, ht]
    · intro k _ hk
      rw [List.getElem_ofFn]
      change tail[(k / n) * n + k % n]?.getD false = tail[k]
      have hindex : (k / n) * n + k % n = k := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      rw [hindex, List.getElem?_eq_getElem hk, Option.getD_some]
  unfold matrixCode packMatrixBits
  rw [hbits]
  exact matrixHeader_split code hlt

/-- Write a width-three formula for the input matrix, or an empty clause for invalid data. -/
def matrixCNFCode (code : List Bool) : List Bool :=
  if MatrixCodeValid code then threeCNFCode (matrixMatchingCode code)
  else boundedCNFCode 0 [[]]

/-- The complete parsimonious matrix-to-3-CNF map is in FP. -/
theorem matrixCNFCode_mem_FP : matrixCNFCode ∈ FP :=
  FPPred.ite_mem_FP matrixCodeValid_fpPred
    (mem_FP_comp matrixMatchingCode_mem_FP threeCNFCode_mem_FP)
    (constFn_mem_FP (boundedCNFCode 0 [[]]))

/-- On a written matrix the construction uses exactly its typed variables and clauses. -/
theorem matrixCNFCode_matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    matrixCNFCode (matrixCode A) = boundedCNFCode (matrixCNF A).1 (matrixCNF A).2 := by
  rw [matrixCNFCode, ite_eq_left (matrixCode_valid A), matrixMatchingCode_matrixCode,
    threeCNFCode_boundedCNFCode]
  rfl

/-- The output count equals the permanent, including both empty and malformed inputs. -/
theorem matrixCNFCode_count (code : List Bool) :
    boundedCNFCount (matrixCNFCode code) = perm01 code := by
  by_cases h : MatrixCodeValid code
  · rw [← matrixCode_decoded h, matrixCNFCode_matrixCode, boundedCNFCount_code,
      perm01_matrixCode]
    exact (matrixCNF_spec _).2.2
  · rw [matrixCNFCode, ite_eq_right h, perm01_of_invalid h, boundedCNFCount_code]
    decide

/-- The canonical matrix formula has a declared domain, width three, and the same count. -/
theorem matrixCNFCode_spec (code : List Bool) :
    ∃ (width : ℕ) (formula : CNF),
      matrixCNFCode code = boundedCNFCode width formula ∧ CNFInWidth width formula ∧
        CNFThree formula ∧ countCNF width formula = perm01 code := by
  by_cases h : MatrixCodeValid code
  · rw [← matrixCode_decoded h]
    let A := matrixEntries code (matrixOrder code)
    exact ⟨(matrixCNF A).1, (matrixCNF A).2, matrixCNFCode_matrixCode A,
      (matrixCNF_spec A).1, (matrixCNF_spec A).2.1,
      (matrixCNF_spec A).2.2.trans (perm01_matrixCode A).symm⟩
  · refine ⟨0, [[]], ?_, ?_, ?_, ?_⟩
    · exact ite_eq_right h
    · simp [CNFInWidth]
    · simp [CNFThree]
    · rw [perm01_of_invalid h]
      decide

/-- The matrix reduction uses the parsimonious width-three normalization of its row and column
formula. This includes zero counts at empty rows or columns and the one empty matching. -/
theorem permanentThreeCNF_spec :
    threeCNFCode ∈ FP ∧
      (∀ width (formula : CNF), CNFInWidth width formula →
        ∃ (size : ℕ) (output : CNF),
          threeCNFCode (boundedCNFCode width formula) = boundedCNFCode size output ∧
          CNFInWidth size output ∧ CNFThree output ∧
          countCNF size output = countCNF width formula) ∧
      matrixCNFCode ∈ FP ∧
      (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool),
        Nonempty (FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A) ≃
          PerfectMatching A) ∧
        matrixCNFCode (matrixCode A) = threeCNFCode
          (boundedCNFCode (edgeCount A) (matrixMatchingCNF A))) ∧
      (∀ code, ∃ (size : ℕ) (output : CNF),
        matrixCNFCode code = boundedCNFCode size output ∧
        CNFInWidth size output ∧ CNFThree output ∧ countCNF size output = perm01 code) ∧
      (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (column : Bool) (i : Fin n),
        (∀ j, (if column then A j i else A i j) = false) →
          [] ∈ matrixMatchingCNF A ∧ boundedCNFCount (matrixCNFCode (matrixCode A)) = 0) ∧
      ∀ A : Matrix (Fin 0) (Fin 0) Bool, boundedCNFCount (matrixCNFCode (matrixCode A)) = 1 := by
  refine ⟨threeCNFCode_mem_FP, threeCNFCode_spec, matrixCNFCode_mem_FP, ?_,
    matrixCNFCode_spec, ?_, ?_⟩
  · intro n A
    refine ⟨⟨matchingCNFEquiv A⟩, ?_⟩
    rw [matrixCNFCode, ite_eq_left (matrixCode_valid A), matrixMatchingCode_matrixCode]
  · intro n A column i h
    have hempty := matrixMatchingCNF_nil_mem column i h
    refine ⟨hempty, ?_⟩
    rw [matrixCNFCode_matrixCode, boundedCNFCount_code, matrixCNF,
      (threeCNFNormalize_spec _ _ (matrixMatchingCNF_inWidth A)).2.2]
    exact countCNF_eq_zero_of_nil_mem hempty
  · intro A
    rw [matrixCNFCode_matrixCode, boundedCNFCount_code, matrixCNF,
      (threeCNFNormalize_spec _ _ (matrixMatchingCNF_inWidth A)).2.2]
    simpa only [edgeCount, Fin.sum_univ_zero, matrixMatchingCNF, List.finRange_zero,
      List.flatMap_nil, List.nil_append] using countCNF_zero_nil

end Permanents
