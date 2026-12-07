import SchubertSandwich.RangeAvoidance.UniformTreeNP
import SchubertSandwich.RangeAvoidance.UniformTreeLeaf
import SchubertSandwich.RangeAvoidance.UniformSemantics

/-! # The unique postorder failure and its NP refutations -/

namespace RangeAvoidance

open Complexity

private theorem append_lt_iff_of_length {a b c d : List Bool} (hlen : a.length = c.length) :
    a ++ b < c ++ d ↔ a < c ∨ a = c ∧ b < d := by
  induction a generalizing c with
  | nil =>
    have hc : c = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst c
    simp
  | cons first a ih =>
    cases c with
    | nil => simp at hlen
    | cons second c =>
      by_cases h : first = second
      · subst second
        change List.Lex (· < ·) (first :: (a ++ b)) (first :: (c ++ d)) ↔
          List.Lex (· < ·) (first :: a) (first :: c) ∨ first :: a = first :: c ∧ b < d
        simp only [List.lex_cons_iff, List.cons.injEq, true_and]
        change a ++ b < c ++ d ↔ a < c ∨ a = c ∧ b < d
        exact ih (Nat.succ.inj hlen)
      · rcases lt_or_gt_of_ne h with hab | hba
        · exact ⟨fun _ => Or.inl (List.Lex.rel hab), fun _ => List.Lex.rel hab⟩
        · have hab : (second :: c) < (first :: a) := List.Lex.rel hba
          have hba' : (second :: c) ++ d < (first :: a) ++ b := List.Lex.rel hba
          simp only [hab.not_gt, hba'.not_gt, List.cons.injEq, h, false_and, or_self]

/-- Bottom pair addresses order the left label first and the right label second. -/
theorem pairAddress_lt_iff {m : ℕ} (a b c d : List.Vector Bool m) :
    a.val ++ b.val < c.val ++ d.val ↔ a < c ∨ a = c ∧ b < d := by
  change a.val ++ b.val < c.val ++ d.val ↔ a.val < c.val ∨ a = c ∧ b.val < d.val
  rw [append_lt_iff_of_length (a.property.trans c.property.symm)]
  exact or_congr Iff.rfl (and_congr (Iff.intro Subtype.ext (congrArg Subtype.val)) Iff.rfl)

/-- A uniform expanding map supplies an iterated map and a unique linear-label failure record.
The record's formatting and local refutations give an NP language for invalidity. -/
theorem postorderFailure_spec (C : List Bool → List Bool) (m : List Bool → ℕ)
    (hC : C ∈ FP) (hm : UnaryFn m) :
    uniformTreeDescend C m ∈ FP ∧
    (fun z : List Bool => (pairTreeLeaf (m (pairFst z)) (pairSnd z)).val) ∈ FP ∧
    (∀ input (root : List.Vector Bool (m input)) path,
      uniformTreeDescend C m (pair input (pair root.val path)) =
        (treeDescend (iteratedMap (uniformTransition C m input)) root path).val) ∧
    (∀ width (a b : List.Vector Bool width) turn,
      pairTreeLeaf width ((a.val ++ b.val) ++ [turn]) = if turn then b else a) ∧
    (∀ width (a b c d : List.Vector Bool width),
      a.val ++ b.val < c.val ++ d.val ↔ a < c ∨ a = c ∧ b < d) ∧
    (∃ invalid ∈ NP, ∀ input code, pair input code ∈ invalid ↔
      ¬EncodedFailureValid (iteratedMap (uniformTransition C m input)) code) ∧
    (∀ input code,
      let D := iteratedMap (uniformTransition C m input)
      ¬EncodedFailureValid D code ↔
        ∃ level, level ≤ 2 * m input + 1 ∧ ∃ side path, path.length ≤ 2 * m input + 1 ∧
          ∃ candidate, failureCodeRefutes D code level side path candidate) ∧
    (∀ input, 0 < m input →
      ∃! code, EncodedFailureValid (iteratedMap (uniformTransition C m input)) code) ∧
    ∀ input code, EncodedFailureValid (iteratedMap (uniformTransition C m input)) code →
      let H := 2 * m input + 1
      let D := iteratedMap (uniformTransition C m input)
      let r := decodeFailureRecord (m input) H code
      code.length = failureRecordLength (m input) H ∧ r.address.length < H ∧
        r.leftSiblings.length = r.address.count true ∧ r.leftSiblings.length ≤ H ∧
        (∃ f, f.toRecord = r ∧ treeRun D (pairTreeLeaf (m input)) H = .failure f) ∧
        (∀ level, level < r.address.length → r.address.getD level false = true →
          treeValid D (fun p => pairTreeLeaf (m input) (r.address.take level ++ [false] ++ p))
            (H - level - 1)
            (.complete (r.leftSiblings.getD ((r.address.take level).count true)
              (zeroWord (m input))))) ∧
        ∀ start, D start ≠ (r.leftRoot, r.rightRoot) := by
  have hleaf := pairTreeLeaf_mem_FP (hm.comp pairFst_mem_FP) pairSnd_mem_FP
  refine ⟨uniformTreeDescend_mem_FP hC hm, hleaf,
    uniformTreeDescend_pair C m, pairTreeLeaf_pair, fun _ => pairAddress_lt_iff, ?_, ?_, ?_, ?_⟩
  · refine ⟨failureInvalidLanguage C m pairFst pairSnd,
      failureInvalidLanguage_mem_NP hC hm pairFst_mem_FP pairSnd_mem_FP, ?_⟩
    intro input code
    simp only [failureInvalidLanguage, Set.mem_ofPred_eq, pairSnd_pair]
    exact Iff.of_eq (congrArg (fun x => ¬EncodedFailureValid
      (iteratedMap (uniformTransition C m x)) code) (pairFst_pair input code))
  · intro input code
    exact encodedFailureInvalid_iff_refutation _ code
  · intro input hpos
    exact existsUnique_encodedFailureRecord hpos (iteratedMap (uniformTransition C m input))
  · intro input code hvalid
    let H := 2 * m input + 1
    let D := iteratedMap (uniformTransition C m input)
    let r := decodeFailureRecord (m input) H code
    have hshape := FailureRecord.Valid.shape D (pairTreeLeaf (m input)) H hvalid.2
    have hbound : r.address.count true ≤ r.address.length := List.count_le_length
    refine ⟨hvalid.1.length, hshape.1, hshape.2,
      hshape.2.le.trans (hbound.trans hshape.1.le), ?_, ?_,
      FailureRecord.Valid.excludes D (pairTreeLeaf (m input)) H hvalid.2⟩
    · obtain ⟨f, hparse, hrun⟩ := hvalid.2
      exact ⟨f, (FailureRecord.parse_eq_some_iff r f).mp hparse,
        treeRun_eq_of_valid D (pairTreeLeaf (m input)) H _ hrun⟩
    · intro level hlevel hright
      change level < r.address.length at hlevel
      have hlocal := (FailureRecord.valid_iff_levels (zeroWord (m input)) D
        (pairTreeLeaf (m input)) H r
        (decodeFailureRecord_shape (m input) H code)).mp hvalid.2
      have hposition : failureSubtreePosition r level false :=
        Or.inr ⟨hlevel, hright, rfl⟩
      simpa only [failureSubtreePath, failureSubtreeHeight, failureSubtreeRoot,
        ite_eq_left hlevel]
        using hlocal.2.2 level false hposition

end RangeAvoidance
