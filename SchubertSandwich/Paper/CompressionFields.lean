import SchubertSandwich.Paper.CompressionParameters
import SchubertSandwich.Encodings.FixedFields

/-! # Fixed fields of a short seed code

The code stores three permutations, a complete witness, an inequality index, the offsets
in increasing nonpivot coordinate order, and the pivot offset. Reading these fields
ignores any suffix used to pad the code to the circuit input width.
-/

namespace Sandwich

open Encodings

/-- The description after its three one-line permutation fields. -/
def shortSeedAfterPermutations (n : ℕ) (code : List Bool) : List Bool :=
  code.drop (permutationFieldBits n)

/-- The full source-cube and slot witness recorded in the description. -/
def shortSeedWitness (n p : ℕ) (code : List Bool) : List Bool :=
  (shortSeedAfterPermutations n code).take (coordinateDimension n * p + slotBits n)

/-- The exact cube-index prefix, in the same order as the verifier witness. -/
def shortSeedCube (n p : ℕ) (code : List Bool) : List Bool :=
  (shortSeedAfterPermutations n code).take (coordinateDimension n * p)

/-- The code starting at its row selector. -/
def shortSeedSelectors (n p : ℕ) (code : List Bool) : List Bool :=
  (shortSeedAfterPermutations n code).drop (coordinateDimension n * p + slotBits n)

/-- The low bit of the inequality index selects the sign of the inverse row. -/
def shortSeedSign (n p : ℕ) (code : List Bool) : Bool :=
  (shortSeedSelectors n p code).headD false

/-- The higher bits of the inequality index, followed by the offsets. -/
def shortSeedAfterSign (n p : ℕ) (code : List Bool) : List Bool :=
  (shortSeedSelectors n p code).drop 1

/-- The quotient of the inequality index by two is the inverse row index. -/
def shortSeedRow (n p : ℕ) (code : List Bool) : ℕ :=
  fixedFieldValue (Nat.clog 2 (coordinateDimension n)) (shortSeedAfterSign n p code) 0

/-- The code starting at its first nonpivot offset. -/
def shortSeedOffsets (n p : ℕ) (code : List Bool) : List Bool :=
  (shortSeedAfterSign n p code).drop (Nat.clog 2 (coordinateDimension n))

/-- The fixed-width offset of one nonpivot coordinate. -/
def shortSeedOrdinary (n p : ℕ) (code : List Bool) (i : ℕ) : ℕ :=
  fixedFieldValue (ordinaryOffsetBits n p) (shortSeedOffsets n p code) i

/-- The last offset in the code. -/
def shortSeedPivot (n p : ℕ) (code : List Bool) : ℕ :=
  fixedFieldValue (pivotOffsetBits n p)
    ((shortSeedOffsets n p code).drop ((coordinateDimension n - 1) * ordinaryOffsetBits n p)) 0

/-- Encode the permutations, witness, slab selectors and offsets in their wire order. -/
def packShortSeed (n p : ℕ) (permutations cube : List Bool)
    (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (negative : Bool)
    (others : Fin (coordinateDimension n - 1) → Fin (2 ^ ordinaryOffsetBits n p))
    (pivot : Fin (2 ^ pivotOffsetBits n p)) : List Bool :=
  permutations ++ cube ++ fixedFieldsBits (slotBits n) 1 (fun _ => slot) ++
    [negative] ++ fixedFieldsBits (Nat.clog 2 (coordinateDimension n)) 1 (fun _ => row) ++
    fixedFieldsBits (ordinaryOffsetBits n p) (coordinateDimension n - 1) others ++
      fixedFieldsBits (pivotOffsetBits n p) 1 (fun _ => pivot)

/-- Packing the correctly sized cube and the offset fields has exactly the short code length. -/
theorem length_packShortSeed (n p : ℕ) (permutations cube : List Bool)
    (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (negative : Bool)
    (others : Fin (coordinateDimension n - 1) → Fin (2 ^ ordinaryOffsetBits n p))
    (pivot : Fin (2 ^ pivotOffsetBits n p))
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * p) :
    (packShortSeed n p permutations cube slot row negative others pivot).length =
      shortSeedBits n p := by
  simp only [packShortSeed, List.length_append, length_fixedFieldsBits, List.length_singleton,
    Nat.one_mul, hpermutations, hcube, shortSeedBits]
  omega

private theorem read_packed_field (w count : ℕ) (values : Fin count → Fin (2 ^ w))
    (suffix : List Bool) (i : Fin count) :
    fixedFieldValue w (fixedFieldsBits w count values ++ suffix) i.val = (values i).val := by
  have h := (fixedFields_append w count (fixedFieldsBits w count values) suffix
    (length_fixedFieldsBits w count values)).trans (fixedFields_fixedFieldsBits w count values)
  exact congrArg (fun fields => (fields i).val) h

private theorem drop_append_exact (head tail : List Bool) :
    (head ++ tail).drop head.length = tail := by
  rw [List.drop_append, List.drop_eq_nil_of_le le_rfl, Nat.sub_self, List.drop_zero,
    List.nil_append]

private theorem take_append_exact (head tail : List Bool) :
    (head ++ tail).take head.length = head := by
  rw [List.take_append, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero,
    List.append_nil]

/-- A packed description recovers the full cube-and-slot witness. -/
theorem shortSeedWitness_packShortSeed (n p : ℕ) (permutations cube : List Bool)
    (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (negative : Bool)
    (others : Fin (coordinateDimension n - 1) → Fin (2 ^ ordinaryOffsetBits n p))
    (pivot : Fin (2 ^ pivotOffsetBits n p))
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * p) (padding : List Bool) :
    shortSeedWitness n p
      (packShortSeed n p permutations cube slot row negative others pivot ++ padding) =
      cube ++ fixedFieldsBits (slotBits n) 1 (fun _ => slot) := by
  let slotBlock := fixedFieldsBits (slotBits n) 1 (fun _ => slot)
  let tail := [negative] ++ fixedFieldsBits (Nat.clog 2 (coordinateDimension n)) 1 (fun _ => row) ++
    fixedFieldsBits (ordinaryOffsetBits n p) (coordinateDimension n - 1) others ++
      fixedFieldsBits (pivotOffsetBits n p) 1 (fun _ => pivot) ++ padding
  have hpack : packShortSeed n p permutations cube slot row negative others pivot ++ padding =
      permutations ++ ((cube ++ slotBlock) ++ tail) := by
    simp only [packShortSeed, slotBlock, tail, List.append_assoc]
  have hlength : coordinateDimension n * p + slotBits n = (cube ++ slotBlock).length := by
    simp only [List.length_append, hcube, slotBlock, length_fixedFieldsBits, Nat.one_mul]
  rw [hpack, shortSeedWitness, shortSeedAfterPermutations, ← hpermutations,
    drop_append_exact, hlength, take_append_exact]

/-- A complete description prefix contains a witness of exactly its specified width. -/
theorem length_shortSeedWitness (n p : ℕ) (code : List Bool)
    (h : permutationFieldBits n + (coordinateDimension n * p + slotBits n) ≤ code.length) :
    (shortSeedWitness n p code).length = coordinateDimension n * p + slotBits n := by
  simp only [shortSeedWitness, shortSeedAfterPermutations, List.length_take, List.length_drop]
  omega

/-- Reading a packed code recovers every field, including with padding after the pivot. -/
theorem fields_packShortSeed (n p : ℕ) (permutations cube : List Bool)
    (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (negative : Bool)
    (others : Fin (coordinateDimension n - 1) → Fin (2 ^ ordinaryOffsetBits n p))
    (pivot : Fin (2 ^ pivotOffsetBits n p))
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * p)
    (padding : List Bool) :
    let code := packShortSeed n p permutations cube slot row negative others pivot ++ padding
    shortSeedCube n p code = cube ∧ shortSeedRow n p code = row.val ∧
      shortSeedSign n p code = negative ∧
      (∀ i : Fin (coordinateDimension n - 1), shortSeedOrdinary n p code i = (others i).val) ∧
      shortSeedPivot n p code = pivot.val := by
  let d := coordinateDimension n
  let rb := Nat.clog 2 d
  let ob := ordinaryOffsetBits n p
  let pb := pivotOffsetBits n p
  let slotBlock := fixedFieldsBits (slotBits n) 1 (fun _ => slot)
  let rowBits := fixedFieldsBits rb 1 (fun _ => row)
  let othersBits := fixedFieldsBits ob (d - 1) others
  let pivotBits := fixedFieldsBits pb 1 (fun _ => pivot)
  let offsets := othersBits ++ (pivotBits ++ padding)
  let tail := [negative] ++ (rowBits ++ offsets)
  let code := packShortSeed n p permutations cube slot row negative others pivot ++ padding
  change shortSeedCube n p code = cube ∧ _
  have hpack : code = permutations ++ (cube ++ (slotBlock ++ tail)) := by
    simp only [code, packShortSeed, slotBlock, rowBits, tail, offsets, othersBits,
      pivotBits, rb, ob, pb, d,
      List.append_assoc]
  have hafterPermutations : shortSeedAfterPermutations n code =
      cube ++ (slotBlock ++ tail) := by
    rw [shortSeedAfterPermutations, hpack, ← hpermutations, drop_append_exact]
  have hslotLen : slotBlock.length = slotBits n := by
    simp only [slotBlock, length_fixedFieldsBits, Nat.one_mul]
  have hsel : shortSeedSelectors n p code = tail := by
    unfold shortSeedSelectors
    rw [hafterPermutations, ← List.append_assoc,
      show coordinateDimension n * p + slotBits n = (cube ++ slotBlock).length by
        rw [List.length_append, hcube, hslotLen], drop_append_exact]
  have hrowLen : rowBits.length = rb := by simp [rowBits, length_fixedFieldsBits]
  have hafter : shortSeedAfterSign n p code = rowBits ++ offsets := by
    rw [shortSeedAfterSign, hsel]
    rfl
  have hoff : shortSeedOffsets n p code = offsets := by
    rw [shortSeedOffsets, hafter]
    change (rowBits ++ offsets).drop rb = offsets
    rw [← hrowLen, drop_append_exact]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shortSeedCube, hafterPermutations, ← hcube, take_append_exact]
  · rw [shortSeedRow, hafter]
    exact read_packed_field rb 1 (fun _ => row) offsets 0
  · rw [shortSeedSign, hsel]
    rfl
  · intro i
    rw [shortSeedOrdinary, hoff]
    exact read_packed_field ob (d - 1) others (pivotBits ++ padding) i
  · have hl : othersBits.length = (d - 1) * ob := length_fixedFieldsBits ob (d - 1) others
    rw [shortSeedPivot, hoff]
    change fixedFieldValue pb ((othersBits ++ (pivotBits ++ padding)).drop ((d - 1) * ob)) 0 =
      pivot.val
    rw [← hl, drop_append_exact]
    exact read_packed_field pb 1 (fun _ => pivot) padding 0

/-- The coordinate at a nonpivot field position, skipping the pivot. -/
def nonpivotAt (pivot position : ℕ) : ℕ :=
  if position < pivot then position else position + 1

/-- The field position of a coordinate distinct from the pivot. -/
def nonpivotOrdinal (pivot coordinate : ℕ) : ℕ :=
  if coordinate < pivot then coordinate else coordinate - 1

/-- A nonpivot field reads an in-range coordinate distinct from the pivot. -/
theorem nonpivotAt_bounds {d pivot position : ℕ} (hpivot : pivot < d)
    (hposition : position < d - 1) :
    nonpivotAt pivot position < d ∧ nonpivotAt pivot position ≠ pivot := by
  unfold nonpivotAt
  split_ifs <;> omega

/-- Every in-range nonpivot coordinate has an in-range field position. -/
theorem nonpivotOrdinal_lt {d pivot coordinate : ℕ} (hpivot : pivot < d)
    (hcoordinate : coordinate < d) (hne : coordinate ≠ pivot) :
    nonpivotOrdinal pivot coordinate < d - 1 := by
  unfold nonpivotOrdinal
  split_ifs <;> omega

/-- Reading the nonpivot field position recovers the coordinate. -/
theorem nonpivotAt_ordinal {pivot coordinate : ℕ} (hne : coordinate ≠ pivot) :
    nonpivotAt pivot (nonpivotOrdinal pivot coordinate) = coordinate := by
  unfold nonpivotAt nonpivotOrdinal
  split_ifs <;> omega

end Sandwich
