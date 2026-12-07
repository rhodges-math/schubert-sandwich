import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectoryChart
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectoryTest
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectoryTuple
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.RowCodes
import Complexitylib.Classes.P.BoundedQuant

/-! # Binary chart and test routing for projected sampling -/

namespace PolynomialSystems

/-- Read the routing chart for a projected test address. -/
def readSamplingProjectionShape (m n d address : ℕ) : SamplingShapeFields :=
  readSamplingShapeFields n d (address / (samplingProjectionAddressOrdinal m n d).size)

/-- Read the test tag and its routing fields. -/
def readSamplingProjectionTest (m n d address : ℕ) : SamplingProjectionFields :=
  readSamplingProjectionFields m n d (address % (samplingProjectionAddressOrdinal m n d).size)

/-- Reading a canonical projection address recovers all six sampling shape fields. -/
theorem readSamplingProjectionShape_index {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) :
    readSamplingProjectionShape m n d ((samplingProjectionOrdinal m n d).index (s, t)).val =
      ⟨(((samplingRowOrdinal m).tuple (n + 1)).index s.rows).val,
        s.outerOrder.val, s.innerOrder.val, s.liftOrder.val,
        s.direction.val, s.chartOrder.val⟩ := by
  unfold readSamplingProjectionShape samplingProjectionOrdinal
  rw [FiniteOrdinal.prod_index_div_apply]
  exact readSamplingShapeFields_index s

/-- Reading the test portion of a canonical projection address recovers its coefficient fields. -/
theorem readSamplingProjectionTest_index {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) :
    readSamplingProjectionTest m n d ((samplingProjectionOrdinal m n d).index (s, t)).val =
      t.fields := by
  unfold readSamplingProjectionTest samplingProjectionOrdinal
  rw [FiniteOrdinal.prod_index_mod_apply]
  exact readSamplingProjectionFields_index t

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Every projection test field is available in binary. -/
structure SamplingProjectionDirectory (f : List Bool → SamplingProjectionFields) : Prop where
  tag : DirectoryNat (fun x => (f x).tag)
  target : DirectoryNat (fun x => (f x).target)
  orderA : DirectoryNat (fun x => (f x).orderA)
  orderB : DirectoryNat (fun x => (f x).orderB)
  coefficient : DirectoryNat (fun x => (f x).coefficient)

namespace DirectoryNat

variable {m n d address : List Bool → ℕ}

/-- The binary directory computes the number of coefficient addresses for a sampling shape. -/
theorem samplingProjectionAddressOrdinal_size (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) :
    DirectoryNat (fun x => (samplingProjectionAddressOrdinal (m x) (n x) (d x)).size) :=
  let A := (hm.add (constant 1)).add (constant 1)
  let D := sampleFactorBound_field hn hd
  let B := sampleTestDegreeBound_field hn hd
  let o := D.add (constant 1)
  let b := B.add (constant 1)
  let t := (D.add B).add (constant 1)
  o.add ((A.mul b).add (A.mul (o.mul (b.mul t))))

/-- The coefficient fields of a sampling projection address have a directory. -/
theorem readSamplingProjectionFields_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hi : DirectoryNat address) :
    SamplingProjectionDirectory
      (fun x => readSamplingProjectionFields (m x) (n x) (d x) (address x)) := by
  let D := sampleFactorBound_field hn hd
  let B := sampleTestDegreeBound_field hn hd
  let dp := D.add (constant 1)
  let bp := B.add (constant 1)
  let tests := (hm.add (constant 2)).mul bp
  let isParameter := hi.lt dp
  let offset := hi.sub dp
  let isTest := offset.lt tests
  let g := offset.sub tests
  let tailB := (D.add B).add (constant 1)
  let tailA := bp.mul tailB
  let tailTarget := dp.mul tailA
  let a := g.mod tailTarget
  let b := a.mod tailA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (branch isParameter (constant 0) (branch isTest (constant 1) (constant 2))).congr ?_
    intro x
    dsimp only [readSamplingProjectionFields]
    split_ifs <;> rfl
  · refine (branch isParameter (constant 0) (branch isTest (offset.div bp) (g.div
    tailTarget))).congr ?_
    intro x
    dsimp only [readSamplingProjectionFields]
    split_ifs <;> rfl
  · refine (branch isParameter (constant 0) (branch isTest (constant 0) (a.div tailA))).congr ?_
    intro x
    dsimp only [readSamplingProjectionFields]
    split_ifs <;> rfl
  · refine (branch isParameter (constant 0) (branch isTest (constant 0) (b.div tailB))).congr ?_
    intro x
    dsimp only [readSamplingProjectionFields]
    split_ifs <;> rfl
  · refine (branch isParameter hi (branch isTest (offset.mod bp) (b.mod tailB))).congr ?_
    intro x
    dsimp only [readSamplingProjectionFields]
    split_ifs <;> rfl

/-- The shape fields of a sampling projection address have a directory. -/
theorem readSamplingProjectionShape_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hi : DirectoryNat address) :
    SamplingShapeDirectory (fun x => readSamplingProjectionShape (m x) (n x) (d x) (address x)) :=
  readSamplingShapeFields_directory hn hd (hi.div (samplingProjectionAddressOrdinal_size hm hn hd))

/-- The test fields of a sampling projection address have a directory. -/
theorem readSamplingProjectionTest_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hi : DirectoryNat address) :
    SamplingProjectionDirectory
      (fun x => readSamplingProjectionTest (m x) (n x) (d x) (address x)) :=
  readSamplingProjectionFields_directory hm hn hd
    (hi.mod (samplingProjectionAddressOrdinal_size hm hn hd))

end DirectoryNat

end RelativizedClasses

/-! # Selected rows and first occurrences in a compact sampling chart -/

namespace PolynomialSystems

/-- One row digit of the chart is addressed from the most significant end. -/
def readSamplingRowCode (m n rowsCode row : ℕ) : ℕ :=
  let R := (samplingRowOrdinal m).size
  rowsCode / R ^ (n - row) % R

/-- Read one row directly from an address in the full projection family. -/
def readSamplingProjectionRow (m n d address row : ℕ) : ℕ :=
  readSamplingRowCode m n (readSamplingProjectionShape m n d address).rowsCode row

/-- The designated row field of an address recovers the encoded row of its sampling shape. -/
theorem readSamplingProjectionRow_index {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (i : Fin (n + 1)) :
    readSamplingProjectionRow m n d ((samplingProjectionOrdinal m n d).index (s, t)).val i.val =
      samplingRowCode s i := by
  unfold readSamplingProjectionRow
  rw [readSamplingProjectionShape_index s t]
  unfold readSamplingRowCode samplingRowCode
  rw [show n - i.val = n + 1 - (i.val + 1) by omega]
  exact FiniteOrdinal.tuple_index_digit (samplingRowOrdinal m) s.rows i

/-- Search only the initial segment preceding the selected row. -/
def samplingProjectionRowFresh (m n d address row : ℕ) : Prop :=
  row < n + 1 ∧ 0 < readSamplingProjectionRow m n d address row ∧
    ∀ j < row, readSamplingProjectionRow m n d address j ≠
      readSamplingProjectionRow m n d address row

/-- The freshness test on a canonical address detects the first active occurrence of a sampling
row. -/
theorem samplingProjectionRowFresh_index {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (i : Fin (n + 1)) :
    samplingProjectionRowFresh m n d ((samplingProjectionOrdinal m n d).index (s, t)).val i.val ↔
      firstActiveRow s.rows i := by
  rw [firstActiveRow_iff_code]
  constructor
  · rintro ⟨_, hpos, hfirst⟩
    rw [readSamplingProjectionRow_index s t i] at hpos
    refine ⟨hpos, fun j hj => ?_⟩
    simpa only [readSamplingProjectionRow_index s t i, readSamplingProjectionRow_index s t j]
      using hfirst j.val hj
  · rintro ⟨hpos, hfirst⟩
    refine ⟨i.isLt, ?_, fun j hj => ?_⟩
    · rwa [readSamplingProjectionRow_index s t i]
    · let k : Fin (n + 1) := ⟨j, hj.trans i.isLt⟩
      change readSamplingProjectionRow m n d _ k.val ≠ _
      rw [readSamplingProjectionRow_index s t k, readSamplingProjectionRow_index s t i]
      exact hfirst k hj

end PolynomialSystems

namespace RelativizedClasses.DirectoryNat

open Complexity PolynomialSystems LinearProgramming

variable {m n d address rowsCode row : List Bool → ℕ}

/-- Shift by an exponent bounded by the chart's unary dimension. -/
theorem readSamplingRowCode_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hbank : DirectoryNat rowsCode) (hi : DirectoryNat row) :
    DirectoryNat (fun x => readSamplingRowCode (m x) (n x) (rowsCode x) (row x)) := by
  have hcap : UnaryFn (fun x => Min.min (row x) (n x)) :=
    (UnaryFn.fromBitsLE_min hi hn).of_eq (fun x => by rw [Nat.fromBitsLE_bits])
  have hshift : UnaryFn (fun x => n x - row x) := (hn.sub hcap).of_eq fun x => by
    by_cases h : row x ≤ n x
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), Nat.sub_self, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  let R := samplingRowOrdinal_size hm
  exact (hbank.div (R.powUnary hshift)).mod R

/-- The projection address and row index determine the selected row's binary code. -/
theorem readSamplingProjectionRow_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (ha : DirectoryNat address) (hi : DirectoryNat row) :
    DirectoryNat (fun x => readSamplingProjectionRow (m x) (n x) (d x) (address x) (row x)) :=
  readSamplingRowCode_directory hm hn
    (readSamplingProjectionShape_directory hm hn hd ha).rowsCode hi

/-- The first-occurrence check needs at most one pass through the unary row dimension. -/
theorem samplingProjectionRowFresh_fpPred (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (ha : DirectoryNat address) (hi : DirectoryNat row) :
    FPPred (fun x => samplingProjectionRowFresh (m x) (n x) (d x) (address x) (row x)) := by
  let cap := hn.add (.const 1)
  let sel := readSamplingProjectionRow_directory hm hn hd ha hi
  have hcap : UnaryFn (fun x => Min.min (row x) (n x + 1)) :=
    (UnaryFn.fromBitsLE_min hi cap).of_eq (fun x => by rw [Nat.fromBitsLE_bits])
  let early := readSamplingProjectionRow_directory (hm.comp pairFst_mem_FP)
    (hn.comp pairFst_mem_FP) (hd.comp pairFst_mem_FP) (ha.comp pairFst_mem_FP)
    (.ofUnary UnaryFn.index)
  let hne := (early.eq (sel.comp pairFst_mem_FP)).not
  refine ((hi.lt (.ofUnary cap)).and (((constant 0).lt sel).and
    (FPPred.forall_lt hcap hne))).of_iff (fun x => ?_)
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, samplingProjectionRowFresh]
  constructor <;> rintro ⟨h, hp, hf⟩ <;> refine ⟨h, hp, ?_⟩
  · rw [min_eq_left h.le] at hf
    exact hf
  · rw [min_eq_left h.le]
    exact hf

end RelativizedClasses.DirectoryNat

/-! # Constraint addresses and lift bits in sampling rows -/

namespace PolynomialSystems

/-- A row is absent, radial, or attached to an input atom. -/
structure SamplingRowFields where
  /-- The tag for the empty row, a lift row, or a test row. -/
  tag : ℕ
  /-- The lift index within a lift row or a test row. -/
  lift : ℕ
  /-- The test kind within a test row. -/
  kind : ℕ
  /-- The input atom selected by a test row. -/
  atom : ℕ

/-- Read a row's tag and the coordinates needed to select its gradient. -/
def readSamplingRowFields (m code : ℕ) : SamplingRowFields :=
  let lift := (code - 1) % 2
  let test := (code - 1) / 2 - 1
  if code = 0 then ⟨0, 0, 0, 0⟩
  else if code < 3 then ⟨1, lift, 0, 0⟩
  else ⟨2, lift, test / m, test % m⟩

/-- The typed source of a row's four natural fields. -/
def samplingRowFields {m : ℕ} : Option (LiftedSignTest (Fin m)) → SamplingRowFields
  | none => ⟨0, 0, 0, 0⟩
  | some (none, b) => ⟨1, b.toNat, 0, 0⟩
  | some (some (j, i), b) => ⟨2, b.toNat, j.val, i.val⟩

/-- Reading a canonical sampling row code returns the row's fields. -/
theorem readSamplingRowFields_index {m : ℕ} (s : Option (LiftedSignTest (Fin m))) :
    readSamplingRowFields m ((samplingRowOrdinal m).index s).val = samplingRowFields s := by
  rcases s with _ | ⟨_ | ⟨j, i⟩, b⟩
  · rfl
  · cases b <;> rfl
  · let k := j.val * m + i.val
    let c := ((samplingRowOrdinal m).index (some (some (j, i), b))).val
    have he : c = 3 + 2 * k + b.toNat := by
      have h := samplingRowOrdinal_add_one (some (some (j, i), b))
      change c + 1 = 4 + 2 * k + b.toNat at h
      omega
    have hbit : b.toNat < 2 := by cases b <;> decide
    have hmod : (3 + 2 * k + b.toNat - 1) % 2 = b.toNat := by omega
    have hdiv : (3 + 2 * k + b.toNat - 1) / 2 - 1 = k := by omega
    have hm := Nat.zero_lt_of_lt i.isLt
    have hkind : k / m = j.val := by
      dsimp [k]
      rw [Nat.mul_comm j.val, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hatom : k % m = i.val := by
      dsimp [k]
      rw [Nat.mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    change readSamplingRowFields m c = _
    rw [he]
    unfold readSamplingRowFields samplingRowFields
    have hzero : ¬ 3 + 2 * k + b.toNat = 0 := by omega
    have hradial : ¬ 3 + 2 * k + b.toNat < 3 := by omega
    rw [ite_eq_right hzero, ite_eq_right hradial, hmod, hdiv, hkind, hatom]

/-- Reading a row of a canonical projection address reconstructs the fields of the selected row. -/
theorem readSamplingProjectionRow_fields {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (i : Fin (n + 1)) :
    readSamplingRowFields m (readSamplingProjectionRow m n d
      ((samplingProjectionOrdinal m n d).index (s, t)).val i.val) =
      samplingRowFields (s.rows i) := by
  rw [readSamplingProjectionRow_index s t i]
  exact readSamplingRowFields_index (s.rows i)

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The row attributes can each be obtained in significant binary form. -/
structure SamplingRowDirectory (f : List Bool → SamplingRowFields) : Prop where
  tag : DirectoryNat (fun x => (f x).tag)
  lift : DirectoryNat (fun x => (f x).lift)
  kind : DirectoryNat (fun x => (f x).kind)
  atom : DirectoryNat (fun x => (f x).atom)

namespace DirectoryNat

variable {m n d address row code : List Bool → ℕ}

/-- A binary row code determines the directory for its decoded fields. -/
theorem readSamplingRowFields_directory (hm : DirectoryNat m) (hc : DirectoryNat code) :
    SamplingRowDirectory (fun x => readSamplingRowFields (m x) (code x)) := by
  let empty := hc.eq (constant 0)
  let radial := hc.lt (constant 3)
  let offset := hc.sub (constant 1)
  let lift := offset.mod (constant 2)
  let test := (offset.div (constant 2)).sub (constant 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (branch empty (constant 0) (branch radial (constant 1) (constant 2))).congr fun x => by
      unfold readSamplingRowFields
      split_ifs <;> rfl
  · exact (branch empty (constant 0) lift).congr fun x => by
      unfold readSamplingRowFields
      split_ifs <;> rfl
  · exact (branch empty (constant 0) (branch radial (constant 0) (test.div hm))).congr fun x => by
      unfold readSamplingRowFields
      split_ifs <;> rfl
  · exact (branch empty (constant 0) (branch radial (constant 0) (test.mod hm))).congr fun x => by
      unfold readSamplingRowFields
      split_ifs <;> rfl

/-- The projection address and row index determine the directory for that row's fields. -/
theorem readProjectionRowFields_directory (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (ha : DirectoryNat address) (hi : DirectoryNat row) :
    SamplingRowDirectory (fun x =>
      readSamplingRowFields (m x)
        (readSamplingProjectionRow (m x) (n x) (d x) (address x) (row x))) :=
  readSamplingRowFields_directory hm (readSamplingProjectionRow_directory hm hn hd ha hi)

end DirectoryNat

end RelativizedClasses

/-! # Routing fields at a valid ordinal in the projection family -/

namespace PolynomialSystems

/-- The first sampling target address is zero. -/
@[simp] theorem samplingTargetOrdinal_none (m : ℕ) :
    ((samplingTargetOrdinal m).index none).val = 0 := rfl

/-- The denominator target occupies address one. -/
@[simp] theorem samplingTargetOrdinal_denominator (m : ℕ) :
    ((samplingTargetOrdinal m).index (some none)).val = 1 := rfl

/-- Atom target addresses follow the first two sampling targets. -/
@[simp] theorem samplingTargetOrdinal_atom {m : ℕ} (i : Fin m) :
    ((samplingTargetOrdinal m).index (some (some i))).val = i.val + 2 := rfl

/-- The value used in the diagonal moment row is the selected digit plus one. -/
theorem readSamplingProjectionRow_value {m n d : ℕ} (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (i : Fin (n + 1)) :
    readSamplingProjectionRow m n d ((samplingProjectionOrdinal m n d).index (s, t)).val i.val + 1 =
      samplingRowValue (s.rows i) := by
  rw [readSamplingProjectionRow_index s t i]
  exact samplingRowOrdinal_add_one (s.rows i)

end PolynomialSystems
