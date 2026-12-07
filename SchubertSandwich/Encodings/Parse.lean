import SchubertSandwich.Encodings.Lists

/-!
# Entries of encoded triples

Each component entry of a natural-number triple is read at a common binary word width.
The width bounds every encoded value.
-/

namespace Encodings

open Complexity

noncomputable section

/-! ### Entries of an encoded triple -/

/-- The working width `2|z| + 2` of the binary arithmetic on the input `z`. -/
def width (z : List Bool) : ℕ := 2 * z.length + 2

/-- The working word width is polynomial-time in unary. -/
theorem width_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) : UnaryFn fun w => width (Z w) :=
  UnaryFn.add (UnaryFn.mul (UnaryFn.const 2) (UnaryFn.length hZ)) (UnaryFn.const 2)

/-- Entry `i` of list `ℓ` of the encoded triple `z`, in binary of width `width z`. -/
def valStr (ℓ i : ℕ) (z : List Bool) : List Bool := numBits (width z) (childStr i (childStr ℓ z))


/-! ### Values on valid inputs -/

/-- The `ℓ`-th list of the triple (empty for `ℓ ≥ 3`). -/
def listOf (a b c : List ℕ) (ℓ : ℕ) : List ℕ := [a, b, c].getD ℓ []

/-- The zeroth list of a triple is its first component. -/
@[simp] theorem listOf_zero (a b c : List ℕ) : listOf a b c 0 = a := rfl

/-- Reading a valid component of a triple returns that list encoding. -/
theorem childStr_encodeTriple (a b c : List ℕ) {ℓ : ℕ} (hℓ : ℓ < 3) :
    childStr ℓ (encodeTriple a b c) = DataEncode.bitstringEncode (listOf a b c ℓ) := by
  rw [encodeTriple, childStr_bitstringEncode]
  rcases ℓ with _ | _ | _ | ℓ
  · rfl
  · rfl
  · rfl
  · omega


/-- Every encoded input entry fits in the working word width. -/
theorem size_le_width (a b c : List ℕ) (ℓ : ℕ) :
    ∀ x ∈ listOf a b c ℓ, x.size ≤ width (encodeTriple a b c) := by
  intro x hx
  have hmem : x ∈ a ++ b ++ c := by
    rcases ℓ with _ | _ | _ | ℓ
    · simp_all
    · change x ∈ b at hx
      simp_all
    · change x ∈ c at hx
      simp_all
    · simp [listOf, List.getD_eq_getElem?_getD] at hx
  have h1 := size_mul_two_le x
  have h2 : (DataEncode.bitstringEncode x).length ≤
      ((a ++ b ++ c).map fun x => (DataEncode.bitstringEncode x).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hmem)
  have h3 := length_encodeTriple a b c
  rw [width]
  omega

/-- The binary word read for a triple entry has that entry as its value. -/
theorem binValLE_valStr (a b c : List ℕ) {ℓ : ℕ} (hℓ : ℓ < 3) (i : ℕ) :
    binValLE (valStr ℓ i (encodeTriple a b c)) = (listOf a b c ℓ).getD i 0 := by
  rw [valStr, childStr_encodeTriple a b c hℓ]
  exact binValLE_numBits_childStr _ _ (size_le_width a b c ℓ)


/-! ### Comparisons -/

/-- Comparing two binary values of equal width is a polynomial-time test. -/
theorem fpred_binValLE_lt {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP)
    (hlen : ∀ z, (Y z).length = (X z).length) :
    FPPred fun z => binValLE (X z) < binValLE (Y z) := by
  have hflag : (fun z => [(ltFlag (X z) (Y z)).headD false]) ∈ FP := by
    refine mem_FP_of_eq (ltFlagFn_mem_FP hX hY) fun z => ?_
    rw [ltFlag_eq _ _ (hlen z)]
    rfl
  refine FPPred.of_iff (FPPred.of_flag hflag) fun z => ?_
  rw [← ltFlag_eq_true_iff _ _ (hlen z), ltFlag_eq _ _ (hlen z)]
  simp

end

end Encodings
