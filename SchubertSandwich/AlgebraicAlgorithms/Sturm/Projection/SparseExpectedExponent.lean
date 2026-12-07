import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.PhysicalKey
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryRecordId

/-! # Exact keys for canonical sparse rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A query's flags are read directly from the numeric directory. -/
noncomputable def sturmSparseExpectedExponent (m D : ℕ) : SturmExpectedExponent := by
  classical
  exact
    { valid := fun j => decide (j < sparseSturmQueryCount m D ∧
        sparseTernaryRecordCanonical m (sparseSturmSupport D) j)
      bit := fun j b => decide (sparseTernaryRecordLiteral m (sparseSturmSupport D) j (b / 2)
        (decide (b % 2 = 1))) }

/-- A sparse expected exponent is valid exactly when its address is in range and its record is
canonical. -/
theorem sturmSparseExpectedExponent_valid (m D j : ℕ) :
    (sturmSparseExpectedExponent m D).valid j = true ↔
      j < sparseSturmQueryCount m D ∧ sparseTernaryRecordCanonical m (sparseSturmSupport D) j := by
  simp only [sturmSparseExpectedExponent, decide_eq_true_eq]

/-- Each expected exponent bit records membership of its coordinate and exponent flag in the sparse
query. -/
theorem sturmSparseExpectedExponent_bit (m D j i : ℕ) (flag : Bool) :
    (sturmSparseExpectedExponent m D).bit j (2 * i + flag.toNat) = true ↔
      sparseTernaryRecordLiteral m (sparseSturmSupport D) j i flag := by
  simp only [sturmSparseExpectedExponent, decide_eq_true_eq]
  have hd : (2 * i + flag.toNat) / 2 = i := by
    cases flag
    · change (2 * i + 0) / 2 = i
      omega
    · change (2 * i + 1) / 2 = i
      omega
  have hm : decide ((2 * i + flag.toNat) % 2 = 1) = flag := by
    cases flag
    · change decide ((2 * i + 0) % 2 = 1) = false
      exact decide_eq_false (by omega)
    · change decide ((2 * i + 1) % 2 = 1) = true
      exact decide_eq_true (by omega)
  rw [hd, hm]

/-- Two flags per coordinate distinguish exponent one and exponent two; both are clear at zero. -/
def SturmExponentRowReads {m : ℕ} (read : ℕ → Bool) (e : Fin m → Fin 3) : Prop :=
  ∀ (i : Fin m) (flag : Bool),
    read (2 * i.val + flag.toNat) = decide (e i = (if flag then 2 else 1))

/-- The canonical sparse query identifier is the unique key matching a supported encoded exponent
row. -/
theorem sturmSparseExpectedExponent_unique {m D t : ℕ} (read : ℕ → Bool) (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t) (hRead : SturmExponentRowReads read e) :
    SturmUniqueKey (sturmSparseExpectedExponent m D) m read ((sparseSturmQueryId D e h).castLE
      hSize) := by
  intro j
  have hLiteral (i : Fin m) (flag : Bool) :
      read (2 * i.val + flag.toNat) = (sturmSparseExpectedExponent m D).bit j.val (2 * i.val
        + flag.toNat) ↔
        (sparseTernaryRecordLiteral m (sparseSturmSupport D) j.val i.val flag ↔
          e i = (if flag then 2 else 1)) := by
    rw [Bool.eq_iff_iff, hRead i flag, decide_eq_true_eq, sturmSparseExpectedExponent_bit]
    exact iff_comm
  have hBits :
      (∀ b < 2 * m, read b = (sturmSparseExpectedExponent m D).bit j.val b) ↔
      (∀ (i : Fin m) (flag : Bool), sparseTernaryRecordLiteral m (sparseSturmSupport D) j.val
        i.val flag ↔
        e i = (if flag then 2 else 1)) := by
    constructor
    · intro hb i flag
      have hi := i.isLt
      apply (hLiteral i flag).mp
      have hFlag : flag.toNat < 2 := by cases flag <;> decide
      exact hb _ (by omega)
    · intro hl b hb
      let i : Fin m := ⟨b / 2, by omega⟩
      let flag := decide (b % 2 = 1)
      have he : 2 * i.val + flag.toNat = b := by
        change 2 * (b / 2) + (decide (b % 2 = 1)).toNat = b
        by_cases hr : b % 2 = 1 <;> simp [hr, Bool.toNat] <;> omega
      exact (congrArg read he.symm).trans ((hLiteral i flag).mpr (hl i flag) |>.trans
        (congrArg ((sturmSparseExpectedExponent m D).bit j.val) he))
  rw [sturmSparseExpectedExponent_valid, hBits, and_assoc]
  by_cases hj : j.val < sparseSturmQueryCount m D
  · simp only [hj, true_and]
    let a : Fin (sparseSturmQueryCount m D) := ⟨j.val, hj⟩
    refine (sparseSturmRecord_eq_id e h a).trans ?_
    exact ⟨fun he => Fin.ext (congrArg (fun k : Fin (sparseSturmQueryCount m D) => k.val) he),
      fun he => Fin.ext (congrArg (fun k : Fin (2 ^ t) => k.val) he)⟩
  · constructor
    · rintro ⟨hh, _⟩
      exact (hj hh).elim
    · intro he
      have hl : j.val < sparseSturmQueryCount m D :=
        (congrArg Fin.val he).trans_lt (sparseSturmQueryId D e h).isLt
      exact (hj hl).elim

/-- The validity and literal bits of the sparse exponent reader are polynomial-time computable. -/
theorem sturmSparseExpectedExponentDirectory {m D : List Bool → ℕ}
    (hm : DirectoryNat m) (hD : DirectoryNat D) :
    SturmExpectedExponentDirectory (fun x => sturmSparseExpectedExponent (m x) (D x)) := by
  let count := sparseSturmSupport_unary hD
  let size := sparseSturmQueryCount_directory hm hD
  constructor
  · intro shape address hs ha
    exact ((ha.lt (size.comp hs)).and (sparseTernaryRecordCanonical_fpPred
      (hm.comp hs) (count.comp hs) ha)).of_iff
      (fun x => (sturmSparseExpectedExponent_valid (m (shape x)) (D (shape x)) (address x)).symm)
  · intro shape address bit hs ha hb
    let two := DirectoryNat.constant 2
    let coord := hb.div two
    let side := (hb.mod two).eq (.constant 1)
    let first := sparseTernaryRecordLiteral_fpPred (hm.comp hs) (count.comp hs) ha coord false
    let second := sparseTernaryRecordLiteral_fpPred (hm.comp hs) (count.comp hs) ha coord true
    refine ((side.and second).or (side.not.and first)).of_iff (fun x => ?_)
    by_cases hx : bit x % 2 = 1 <;> simp [sturmSparseExpectedExponent, hx]

end RelativizedClasses
