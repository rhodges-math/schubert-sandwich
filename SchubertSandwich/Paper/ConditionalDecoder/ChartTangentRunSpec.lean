import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentWidth

/-! # Exact execution of the ordered tangent sweep on its compact arithmetic table -/

noncomputable section

namespace Sandwich.TangentSweep

open Complexity Encodings

private def chartGatePrefix {ι : Type*} {p : TargetRationalProgram ι} (lits
    : RationalProgramLiterals p)
    (index : ι → ℕ) (count : ℕ) (hcount : count ≤ p.size) : List (List Bool) :=
  List.ofFn fun i : Fin count =>
    let j := Fin.castLE hcount i
    chartArithmeticGateWord index (lits.literal j) (p.gate j)

private theorem chartGatePrefix_eq_take {ι : Type*} {p : TargetRationalProgram ι}
    (lits : RationalProgramLiterals p) (index : ι → ℕ) (count : ℕ) (hcount : count ≤ p.size) :
    chartGatePrefix lits index count hcount =
      (List.ofFn (fun j => chartArithmeticGateWord index (lits.literal j) (p.gate j))).take
        count := by
  unfold chartGatePrefix
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, min_eq_left hcount]
  · intro i hi _
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
    rfl

private theorem chartTangentFold_prefix {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    (lits : RationalProgramLiterals p) {count : ℕ} (order : ι ≃ Fin count)
    {D : Set (ι → ℝ)} (hp : p.Valid D 4) (k : ℕ) (hk : k ≤ p.size) :
    let index := fun j : ι => (order j).val
    let original := pair (chartProgramWord index lits) (bitstringListCode [])
    (chartGatePrefix lits index k hk).reverse.foldr
      (chartTangentCombine (List.replicate count true)) original = (buildOrdered lits order k
        hk).code order := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let index := fun j : ι => (order j).val
    let original := pair (chartProgramWord index lits) (bitstringListCode [])
    have hprefix :
        chartGatePrefix lits index (k + 1) hk =
          chartGatePrefix lits index k (Nat.le_of_succ_le hk) ++
            [chartArithmeticGateWord index (lits.literal ⟨k, hk⟩) (p.gate ⟨k, hk⟩)] := by
      simp only [chartGatePrefix, List.ofFn_succ_last]
      rfl
    dsimp only
    rw [hprefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldr_cons,
      ih (Nat.le_of_succ_le hk)]
    unfold chartTangentCombine
    rw [List.length_replicate]
    exact chartTangentRow_spec (buildOrdered lits order k (Nat.le_of_succ_le hk)) order hk lits hp
      (buildOrdered_correct lits order k (Nat.le_of_succ_le hk))
      (buildOrdered_original_val lits order k (Nat.le_of_succ_le hk))

/-- The packed run has the exact symbolic program and row references of the full forward
derivative. -/
theorem chartTangentRun_spec {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    (lits : RationalProgramLiterals p) {count : ℕ} (order : ι ≃ Fin count)
    {D : Set (ι → ℝ)} (hp : p.Valid D 4) :
    chartTangentRun count (chartProgramWord (fun j => (order j).val) lits) =
      (buildOrdered lits order p.size le_rfl).code order := by
  let index := fun j : ι => (order j).val
  let word := chartProgramWord index lits
  let gates := List.ofFn (fun i => chartArithmeticGateWord index (lits.literal i) (p.gate i))
  let original := pair word (bitstringListCode [])
  have reverse : reverseChartTable word = bitstringListCode gates.reverse :=
    reverseChartTable_spec _
  have hlen : gates.length = p.size := List.length_ofFn
  have seq (skip : ℕ) :
      gates.reverse.drop skip = (chartGatePrefix lits index (p.size - skip) (Nat.sub_le _
        _)).reverse := by
    rw [chartGatePrefix_eq_take, List.drop_reverse, hlen]
  have full :
      gates.reverse.foldr (chartTangentCombine (List.replicate count true)) original =
        (buildOrdered lits order p.size le_rfl).code order := by
    rw [show gates = chartGatePrefix lits index p.size le_rfl from rfl]
    exact chartTangentFold_prefix lits order hp _ le_rfl
  unfold chartTangentRun
  rw [reverse, chartProgramWord_count, chartContextRun_eq_foldr, full]
  intro skipped _
  rw [seq, chartTangentFold_prefix lits order hp, List.length_replicate]
  exact buildOrdered_code_length_le lits order _ _ hp

end Sandwich.TangentSweep
