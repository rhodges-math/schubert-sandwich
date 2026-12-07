import SchubertSandwich.DyadicEvaluation.Arithmetic.NatMatrixJets
import SchubertSandwich.LinearProgramming.Vectors.Blocks
import Mathlib.Tactic.FinCases

/-!
# Uniform row-major encodings of matrix derivative arrays

A state stores the value matrix, the first derivative matrices, and the mixed second derivative
matrices in that order. Natural indices allow both dimensions to vary with the encoded input.
-/

namespace DyadicEvaluation

open LinearProgramming RationalRotations

/-- The row-major position of a column within a row of fixed width. -/
def rowMajorIndex (row column width : ℕ) : ℕ := row * width + column

/-- Dividing a row-major position by its row width recovers the row. -/
theorem rowMajorIndex_div {column width : ℕ} (row : ℕ) (h : column < width) :
    rowMajorIndex row column width / width = row := by
  unfold rowMajorIndex
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

/-- Reducing a row-major position modulo its row width recovers the column. -/
theorem rowMajorIndex_mod {column width : ℕ} (row : ℕ) (h : column < width) :
    rowMajorIndex row column width % width = column := by
  exact Nat.mul_add_mod_of_lt h

/-- An entry inside a rectangular array has index below the array's length. -/
theorem rowMajorIndex_lt {row column rows width : ℕ} (hr : row < rows) (hc : column < width) :
    rowMajorIndex row column width < rows * width := by
  have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul] at h
  unfold rowMajorIndex
  omega

/-- The number of integer entries stored for matrix dimension `n` and derivative dimension `d`. -/
def natJetStateLength (n d : ℕ) : ℕ := (1 + d + d * d) * n * n

/-- The position of a matrix entry within one value or derivative component block. -/
def natJetIndex (n component i j : ℕ) : ℕ := rowMajorIndex (rowMajorIndex component i n) j n

/-- The integer selected by one position of the uniform derivative-array state. -/
def natJetComponent {R : Type*} (d : ℕ) (a : NatMatrixJet R) (c i j : ℕ) : R :=
  if c = 0 then a.value i j
  else if c ≤ d then a.first (c - 1) i j
  else a.second ((c - (d + 1)) / d) ((c - (d + 1)) % d) i j

/-- Decode the component and matrix coordinates of one position in the uniform state. -/
def natJetEntry {R : Type*} (n d : ℕ) (a : NatMatrixJet R) (q : ℕ) : R :=
  natJetComponent d a (q / n / n) (q / n % n) (q % n)

/-- Component code zero selects the matrix value. -/
theorem natJetComponent_value {R : Type*} (d : ℕ) (a : NatMatrixJet R) (i j : ℕ) :
    natJetComponent d a 0 i j = a.value i j := rfl

/-- A first derivative component code selects its natural derivative direction. -/
theorem natJetComponent_first {R : Type*} {d u : ℕ} (a : NatMatrixJet R)
    (hu : u < d) (i j : ℕ) :
    natJetComponent d a (u + 1) i j = a.first u i j := by
  simp only [natJetComponent, show u + 1 ≠ 0 by omega, show u + 1 ≤ d by omega,
    ↓reduceIte, Nat.add_sub_cancel]

/-- A second derivative component code selects its two natural derivative directions. -/
theorem natJetComponent_second {R : Type*} {d u v : ℕ} (a : NatMatrixJet R)
    (hv : v < d) (i j : ℕ) :
    natJetComponent d a (1 + d + rowMajorIndex u v d) i j = a.second u v i j := by
  simp only [natJetComponent, show 1 + d + rowMajorIndex u v d ≠ 0 by omega,
    show ¬1 + d + rowMajorIndex u v d ≤ d by omega, ↓reduceIte,
    show 1 + d + rowMajorIndex u v d - (d + 1) = rowMajorIndex u v d by omega,
    rowMajorIndex_div _ hv, rowMajorIndex_mod _ hv]

/-- Every stored component code selects a value, first derivative, or mixed second derivative. -/
theorem natJetComponent_cases {d c : ℕ} (hc : c < 1 + d + d * d) :
    c = 0 ∨ (∃ u < d, c = u + 1) ∨
      ∃ u < d, ∃ v < d, c = 1 + d + rowMajorIndex u v d := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  by_cases hcd : c ≤ d
  · exact Or.inr (Or.inl ⟨c - 1, by omega, by omega⟩)
  have hd : 0 < d := by nlinarith
  have hr : c - (d + 1) < d * d := by omega
  have hu : (c - (d + 1)) / d < d := (Nat.div_lt_iff_lt_mul hd).2 hr
  have hv : (c - (d + 1)) % d < d := Nat.mod_lt _ hd
  refine Or.inr (Or.inr ⟨_, hu, _, hv, ?_⟩)
  have hrec := Nat.div_add_mod' (c - (d + 1)) d
  unfold rowMajorIndex
  omega

/-- The fixed-width word vector storing the complete finite matrix derivative state. -/
def natJetStr (W n d : ℕ) (a : NatMatrixJet ℤ) : List Bool :=
  vecStr W (natJetEntry n d a) (natJetStateLength n d)

/-- The derivative state has one fixed-width word per matrix derivative entry. -/
theorem length_natJetStr (W n d : ℕ) (a : NatMatrixJet ℤ) :
    (natJetStr W n d a).length = natJetStateLength n d * W := length_vecStr _ _ _

/-- Decoding the nested row-major index preserves its component and matrix coordinates. -/
theorem natJetEntry_index {R : Type*} (n d : ℕ) (a : NatMatrixJet R) (c : ℕ) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    natJetEntry n d a (natJetIndex n c i j) =
      if c = 0 then a.value i j else if c ≤ d then a.first (c - 1) i j
        else a.second ((c - (d + 1)) / d) ((c - (d + 1)) % d) i j := by
  simp only [natJetEntry, natJetComponent, natJetIndex,
    rowMajorIndex_div _ hj, rowMajorIndex_div _ hi,
    rowMajorIndex_mod _ hj, rowMajorIndex_mod _ hi]

/-- Every stored value or derivative component index lies inside the state. -/
theorem natJetIndex_lt {n d c i j : ℕ} (hc : c < 1 + d + d * d) (hi : i < n) (hj : j < n) :
    natJetIndex n c i j < natJetStateLength n d :=
  rowMajorIndex_lt (rowMajorIndex_lt hc hi) hj

/-- Reading any valid component code recovers its signed matrix-entry word. -/
theorem natJetStr_read_component (W n d : ℕ) (a : NatMatrixJet ℤ) {c i j : ℕ}
    (hc : c < 1 + d + d * d) (hi : i < n) (hj : j < n) :
    blockOf W (natJetStr W n d a) (natJetIndex n c i j) =
      word W (natJetComponent d a c i j) := by
  rw [natJetStr, blockOf_vecStr (natJetIndex_lt hc hi hj), natJetEntry_index n d a c hi hj]
  rfl

/-- The component code of a finite value, first derivative or mixed second derivative. -/
def finiteJetComponentCode (d : ℕ) (order : Fin 3) (u v : Fin d) : ℕ :=
  match order.val with
  | 0 => 0
  | 1 => u.val + 1
  | _ => 1 + d + rowMajorIndex u.val v.val d

/-- The row-major position of a selected finite matrix derivative component. -/
def finiteJetIndex (n d : ℕ) (order : Fin 3) (u v : Fin d) (i j : Fin n) : ℕ :=
  natJetIndex n (finiteJetComponentCode d order u v) i.val j.val

/-- Every finite derivative-component code has a quadratic dimension bound. -/
theorem finiteJetComponentCode_lt (d : ℕ) (order : Fin 3) (u v : Fin d) :
    finiteJetComponentCode d order u v < 1 + d + d * d := by
  fin_cases order <;> simp only [finiteJetComponentCode]
  · omega
  · omega
  · have h := rowMajorIndex_lt u.isLt v.isLt
    omega

/-- Exactly the value order selects component code zero. -/
theorem finiteJetComponentCode_eq_zero_iff (d : ℕ) (order : Fin 3) (u v : Fin d) :
    finiteJetComponentCode d order u v = 0 ↔ order.val = 0 := by
  rcases order with ⟨_ | _ | k, h⟩ <;> simp [finiteJetComponentCode, rowMajorIndex]

/-- Every finite value or derivative query lies within its encoded state. -/
theorem finiteJetIndex_lt (n d : ℕ) (order : Fin 3) (u v : Fin d) (i j : Fin n) :
    finiteJetIndex n d order u v i j < natJetStateLength n d := by
  exact natJetIndex_lt (finiteJetComponentCode_lt d order u v) i.isLt j.isLt

/-- A finite query index selects exactly its matrix jet component. -/
theorem natJetEntry_finite_component {R : Type*} (n d : ℕ) (a : NatMatrixJet R)
    (order : Fin 3) (u v : Fin d) (i j : Fin n) :
    natJetEntry n d a (finiteJetIndex n d order u v i j) =
      jetComponent (matrixEntryJet (matrixJetOfNat n d a) i j) order u v := by
  unfold finiteJetIndex
  rw [natJetEntry_index n d a _ i.isLt j.isLt]
  fin_cases order <;> simp only [finiteJetComponentCode]
  · rfl
  · exact natJetComponent_first a u.isLt i.val j.val
  · exact natJetComponent_second a v.isLt i.val j.val

end DyadicEvaluation
