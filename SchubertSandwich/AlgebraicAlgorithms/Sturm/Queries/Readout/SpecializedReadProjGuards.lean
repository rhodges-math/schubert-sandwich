import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadDegreeGuard
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadPivotModel
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Directory

/-! # Degree and active-pivot guards read only the previous projection row -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Each column index for one specialized branch is computed on compact addresses. -/
structure SturmEndpointColumnDirectory (C : List Bool → SturmEndpointColumns) : Prop where
  leftNumerator : SturmBitAddress (fun x => (C x).leftNumerator)
  rightNumerator : SturmBitAddress (fun x => (C x).rightNumerator)
  pivot : SturmBitAddress (fun x => (C x).pivot)
  leftLeading : DirectoryNat (fun x => (C x).leftLeading)
  rightLeading : DirectoryNat (fun x => (C x).rightLeading)
  localLeading : ∀ {shape : List Bool → List Bool} {u v w : List Bool → ℕ},
    shape ∈ FP → DirectoryNat u → DirectoryNat v → DirectoryNat w →
      DirectoryNat (fun x => (C (shape x)).localLeading (u x) (v x) (w x))

/-- Read the nonzero bit for the addressed numerator coefficient on the selected side. -/
def sturmNumeratorPresence (base : ℕ) (C : SturmEndpointColumns) (row : Bool) (i : ℕ)
    : AddressedGate :=
  sturmProjectionSignRoute base (if row then C.rightNumerator i else C.leftNumerator i) 0

/-- Load the coefficient presence bits of the left row, then the right row. -/
def sturmProjectionDegreeRoute (q base : ℕ) (C : SturmEndpointColumns) (i : ℕ) : AddressedGate :=
  if i < 2 ^ q then sturmNumeratorPresence base C false i
  else sturmNumeratorPresence base C true (i - 2 ^ q)

/-- Compute both degree guards from the coefficient numerator columns. -/
def sturmProjectionDegreeGuards (S : LayerSchedule) (q base : ℕ) (C : SturmEndpointColumns)
    : LayerSchedule :=
  S.routeInto (sturmDegreeGuardBank q) (sturmProjectionDegreeRoute q base C)

private theorem sturmProjectionDegreeArguments {S : LayerSchedule} {q base : ℕ}
    (C : SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) :
    let read := S.contents input S.depth
    (fun i : Fin (2 * 2 ^ q) => (sturmProjectionDegreeRoute q base C i.val).eval read) =
      carryInputs (fun i => (sturmNumeratorPresence base C false i.val).eval read)
        (fun i => (sturmNumeratorPresence base C true i.val).eval read) := by
  intro read
  funext i
  unfold sturmProjectionDegreeRoute carryInputs
  by_cases hi : i.val < 2 ^ q
  · rw [ite_eq_left hi, dite_eq_left hi]
  · rw [ite_eq_right hi, dite_eq_right hi]

private theorem sturmNumeratorPresence_spec {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a : SymbolicSturmRow R) (ha : f a.denominator ≠ 0) {read : ℕ → Bool} {base column j : ℕ}
    (h : SturmProjectionSignAt read base column (SignType.sign (f (a.numerator.coeff j)))) :
    (sturmProjectionSignRoute base column 0).eval read = true ↔ (a.specialize f).coeff j ≠ 0 := by
  rw [h.present, decide_eq_true_eq]
  change SignType.sign (f (a.numerator.coeff j)) ≠ (0 : SignType) ↔ _
  simp only [ne_eq, sign_eq_zero_iff]
  rw [← coeff_map, SymbolicSturmRow.numerator_map f a ha, coeff_C_mul]
  exact mul_ne_zero_iff.trans (and_iff_right ha)

/-- Exactly the two specialized nonzero degrees pass these addressed guards. -/
theorem sturmProjectionDegreeGuards_spec {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a b : SymbolicSturmRow R) (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    {S : LayerSchedule} {q base : ℕ} (C : SturmEndpointColumns) (input : Fin S.literalCount → Bool)
    {m n : ℕ}
    (h : SturmEndpointSignReads f a b m n (2 ^ q) C (S.contents input S.depth) base)
    (hLeft : (a.specialize f).natDegree < 2 ^ q) (hRight : (b.specialize f).natDegree < 2 ^ q)
    (row : Fin 2) (degree : Fin (2 ^ q)) :
    let T := sturmProjectionDegreeGuards S q base C
    let p := if row.val = 0 then a.specialize f else b.specialize f
    T.contents input T.depth (row.val * (firstPassingSchedule q).width + degree.rev.val) = true ↔
      p ≠ 0 ∧ p.natDegree = degree.val := by
  intro T p
  unfold T sturmProjectionDegreeGuards
  let read := S.contents input S.depth
  have hArgs : (fun i : Fin (sturmDegreeGuardBank q).literalCount =>
      (sturmProjectionDegreeRoute q base C i.val).eval read) =
      carryInputs (fun i => (sturmNumeratorPresence base C false i.val).eval read)
        (fun i => (sturmNumeratorPresence base C true i.val).eval read) :=
    sturmProjectionDegreeArguments C input
  rw [LayerSchedule.routeInto_contents, hArgs, sturmDegreeGuardBank_read]
  unfold p
  by_cases he : row.val = 0
  · simp only [he, ite_true]
    exact sturmDegreeGuardAt_spec _ hLeft _ (fun i => sturmNumeratorPresence_spec f a ha
      (h.leftNumerator i)) degree
  · simp only [he, ite_false]
    exact sturmDegreeGuardAt_spec _ hRight _ (fun i => sturmNumeratorPresence_spec f b hb
      (h.rightNumerator i)) degree

/-- A guard reads just the one coefficient flag prescribed by its compact address. -/
theorem sturmProjectionDegreeGuardsDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q base : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat base)
    {C : List Bool → SturmEndpointColumns} (hC : SturmEndpointColumnDirectory C) :
    LayerDirectory (fun x => sturmProjectionDegreeGuards (S x) (q x) (base x) (C x)) := by
  unfold sturmProjectionDegreeGuards
  apply hS.routeInto (sturmDegreeGuardBankDirectory hq)
  intro shape layer wire hs _ hi
  let N := (DirectoryNat.twoPow hq).comp hs
  let b := hb.comp hs
  let z := DirectoryNat.constant 0
  exact .branch (hi.lt N) (sturmProjectionSignRoute_directory b (hC.leftNumerator hs hi) z)
    (sturmProjectionSignRoute_directory b (hC.rightNumerator hs (hi.sub N)) z)

/-- Descending slots above the left degree are padding. -/
def sturmProjectionPivotRoute (q base m : ℕ) (C : SturmEndpointColumns) (j : ℕ) : AddressedGate :=
  let d := 2 ^ q - (j + 1)
  if d ≤ m then sturmProjectionSignRoute base (C.pivot d) 0 else .constant false

/-- Rank the active projected pivots using the packed determinant signs. -/
def sturmProjectionPivotRanks (S : LayerSchedule) (q base m : ℕ) (C : SturmEndpointColumns)
    : LayerSchedule :=
  S.routeInto (rankMatchingSchedule q) (sturmProjectionPivotRoute q base m C)

/-- The rank circuit on projected pivots has a polynomial-time directory from the endpoint
columns. -/
theorem sturmProjectionPivotRanksDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q base m : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat base) (hm : DirectoryNat m)
    {C : List Bool → SturmEndpointColumns} (hC : SturmEndpointColumnDirectory C) :
    LayerDirectory (fun x => sturmProjectionPivotRanks (S x) (q x) (base x) (m x) (C x)) := by
  unfold sturmProjectionPivotRanks
  apply hS.routeInto (rankMatchingDirectory hq)
  intro shape layer wire hs _ hi
  let z := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let d := ((DirectoryNat.twoPow hq).comp hs).sub (hi.add one)
  exact .branch (d.le (hm.comp hs)) (sturmProjectionSignRoute_directory (hb.comp hs)
    (hC.pivot hs d) z)
    (DirectoryGate.constant false)

end RelativizedClasses
