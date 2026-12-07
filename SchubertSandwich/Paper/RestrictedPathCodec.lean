import SchubertSandwich.Paper.RestrictedPathRepresentation

/-! # Fixed-width coding of transpositions

Each recorded cut contributes two consecutive fields in its natural order. The
standard fixed-field equivalence makes the serialized endpoints unique on exact-length words.
-/

namespace Sandwich

open Encodings

private def pathSlotValue {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin (2 * m)) : Fin (2 ^ n) :=
  let cut : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
  let p := if i.val % 2 = 0 then (edges cut).1 else (edges cut).2
  ⟨p.val, p.isLt.trans Nat.lt_two_pow_self⟩

/-- Write the two endpoints of each cut in increasing cut order. -/
def pathWitnessCode {n m : ℕ} (edges : Fin m → Fin n × Fin n) : List Bool :=
  fixedFieldsBits n (2 * m) (pathSlotValue edges)

/-- A canonically written chain has two width-n fields per recorded cut. -/
theorem length_pathWitnessCode {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    (pathWitnessCode edges).length = 2 * m * n :=
  length_fixedFieldsBits _ _ _

private theorem pathEndpoint_pathWitnessCode {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (offset : ℕ) (hoffset : offset < 2) :
    pathEndpoint n (pathWitnessCode edges) j.val offset =
      (if offset = 0 then (edges j).1.val else (edges j).2.val) := by
  let i : Fin (2 * m) := ⟨2 * j.val + offset, by have := j.isLt; omega⟩
  have h := congrArg Fin.val (congrFun (fixedFields_fixedFieldsBits n (2 * m)
    (pathSlotValue edges)) i)
  change fixedFieldValue n (pathWitnessCode edges) i.val = (pathSlotValue edges i).val at h
  unfold pathEndpoint
  change min (fixedFieldValue n (pathWitnessCode edges) i.val) n = _
  rw [h]
  have hdiv : i.val / 2 = j.val := by change (2 * j.val + offset) / 2 = j.val; omega
  have hmod : i.val % 2 = offset := by change (2 * j.val + offset) % 2 = offset; omega
  simp only [pathSlotValue, hdiv, hmod]
  split
  · exact min_eq_left (edges j).1.isLt.le
  · exact min_eq_left (edges j).2.isLt.le

/-- Every canonical field decodes to an in-range endpoint. -/
theorem pathWitnessCode_bounded {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) :
    pathEndpoint n (pathWitnessCode edges) j.val 0 < n ∧
      pathEndpoint n (pathWitnessCode edges) j.val 1 < n := by
  rw [pathEndpoint_pathWitnessCode edges j 0 (by decide),
    pathEndpoint_pathWitnessCode edges j 1 (by decide)]
  exact ⟨(edges j).1.isLt, (edges j).2.isLt⟩

/-- The inverse field reader returns every original ordered pair. -/
theorem pathWitnessEdges_pathWitnessCode {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    pathWitnessEdges (pathWitnessCode edges) (pathWitnessCode_bounded edges) = edges := by
  funext j
  apply Prod.ext <;> apply Fin.ext
  · exact pathEndpoint_pathWitnessCode edges j 0 (by decide)
  · exact pathEndpoint_pathWitnessCode edges j 1 (by decide)

private theorem fixedFieldValue_of_bounded {n : ℕ} {witness : List Bool} {j offset : ℕ}
    (h : pathEndpoint n witness j offset < n) :
    fixedFieldValue n witness (2 * j + offset) = pathEndpoint n witness j offset := by
  change min (fixedFieldValue n witness (2 * j + offset)) n < n at h
  unfold pathEndpoint
  exact (min_eq_left (by omega)).symm

/-- Exact-length strings with in-range decoded endpoints are uniquely determined by those
endpoints, including the case of no fields. -/
theorem pathWitnessEdges_injective {n m : ℕ} {a b : List Bool}
    (ha : a.length = 2 * m * n) (hb : b.length = 2 * m * n)
    (hA : ∀ j : Fin m, pathEndpoint n a j.val 0 < n ∧ pathEndpoint n a j.val 1 < n)
    (hB : ∀ j : Fin m, pathEndpoint n b j.val 0 < n ∧ pathEndpoint n b j.val 1 < n)
    (h : pathWitnessEdges a hA = pathWitnessEdges b hB) : a = b := by
  have heq : fixedFields n (2 * m) a = fixedFields n (2 * m) b := by
    funext i
    apply Fin.ext
    change fixedFieldValue n a i.val = fixedFieldValue n b i.val
    let j : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
    have hrem : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hsplit : i.val = 2 * j.val + i.val % 2 := (Nat.div_add_mod i.val 2).symm
    have hfields := congrFun h j
    rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hzero | hone
    · rw [hsplit, hzero, fixedFieldValue_of_bounded (hA j).1,
        fixedFieldValue_of_bounded (hB j).1]
      exact congrArg (fun p : Fin n × Fin n => p.1.val) hfields
    · rw [hsplit, hone, fixedFieldValue_of_bounded (hA j).2,
        fixedFieldValue_of_bounded (hB j).2]
      exact congrArg (fun p : Fin n × Fin n => p.2.val) hfields
  exact congrArg Subtype.val (fixedFields_injective n (2 * m)
    (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)

end Sandwich
