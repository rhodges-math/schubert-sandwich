import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Core

/-! # Exact specialized branch guards and retained projection signs -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- When every side route is a copy, the circuit is followed by the unchanged source frame. -/
theorem sturmCarryFrame_copy {S W : LayerSchedule} (input : Fin S.literalCount → Bool) (i : ℕ) :
    let T := sturmCarryFrame S W S.width AddressedGate.copy
    T.contents input T.depth (W.width + i) = S.contents input S.depth i := by
  intro T
  by_cases hi : i < S.width
  · exact sturmCarryFrame_retained S W S.width AddressedGate.copy input ⟨i, hi⟩
  · have hW : T.width = W.width + S.width := by
      show max S.width (W.width + S.width) = W.width + S.width
      exact max_eq_right (Nat.le_add_left _ _)
    rw [contents_zero_outside _ _ _ _ (show ¬ W.width + i < T.width by rwa [hW,
      Nat.add_lt_add_iff_left]),
      contents_zero_outside _ _ _ _ hi]

/-- If a reader is shifted by an offset, the same projected sign is available at the shifted base
address. -/
theorem SturmProjectionSignAt.shifted {read next : ℕ → Bool} {base column offset : ℕ}
    {sign : SignType}
    (h : SturmProjectionSignAt read base column sign) (he : ∀ i, next (offset + i) = read i) :
    SturmProjectionSignAt next (offset + base) column sign := by
  unfold SturmProjectionSignAt sturmProjectionSignAddress at *
  simpa only [Nat.add_assoc, he] using h

/-- Moving the entire packed sign input by an offset preserves all endpoint read conditions. -/
theorem SturmEndpointSignReads.shifted {R : Type*} [CommRing R] {f : R →+* ℝ} {a b
    : SymbolicSturmRow R}
    {m n c : ℕ} {C : SturmEndpointColumns} {read next : ℕ → Bool} {base offset : ℕ}
    (h : SturmEndpointSignReads f a b m n c C read base) (he : ∀ i, next (offset + i) = read i) :
    SturmEndpointSignReads f a b m n c C next (offset + base) :=
  ⟨fun j => (h.leftNumerator j).shifted he, fun j => (h.rightNumerator j).shifted he,
    fun j => (h.pivot j).shifted he, h.leftLeading.shifted he, h.rightLeading.shifted he,
    fun u v w => (h.localLeading u v w).shifted he⟩

namespace SturmProjectionBranch

/-- The degree frame preserves the packed endpoint signs at the offset following the degree
circuit. -/
theorem degreeFrame_signs {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base) :
    let D := B.degreeFrame S
    SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (D.contents input D.depth) ((B.degreeWorker S).width + B.base) :=
  h.shifted (fun i => sturmCarryFrame_copy input i)

/-- The addressed degree guard accepts exactly when the selected specialized polynomial is nonzero
and has its proposed degree. -/
theorem degreeFrame_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base)
    (hCapLeft : (a.specialize f).natDegree < B.capacity) (hCapRight : (b.specialize f).natDegree
      < B.capacity)
    (hm : B.leftDegree < B.capacity) (hn : B.rightDegree < B.capacity) (side : Bool) :
    let D := B.degreeFrame S
    let p := if side then b.specialize f else a.specialize f
    D.contents input D.depth (B.guardAddress side) = true ↔
      p ≠ 0 ∧ p.natDegree = (if side then B.rightDegree else B.leftDegree) := by
  intro D p
  let W := B.degreeWorker S
  let seed := fun i : Fin S.width => S.contents input S.depth i.val
  let source := bitSource S.width
  let d : Fin B.capacity := if side then ⟨B.rightDegree, hn⟩ else ⟨B.leftDegree, hm⟩
  let row : Fin 2 := if side then 1 else 0
  let A := firstPassingSchedule B.q
  let bit := d.rev.castLE A.resultCount_le
  let i : Fin W.resultCount := ⟨row.val * A.width + bit.val, block_address_lt row bit⟩
  have hAddr : i.val = B.guardAddress side := by cases side <;> simp [i, row, bit, d, guardAddress,
    Fin.rev, A]
  have hRead := sturmCarryFrame_read S W S.width AddressedGate.copy input i
  change D.contents input D.depth i.val = W.circuit.eval seed i at hRead
  rw [hAddr] at hRead
  rw [hRead, W.eval_eq_contents seed i]
  have hS : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (source.contents seed source.depth) B.base := by
    change SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (source.contents seed 0) B.base
    rwa [sturmCopySource_contents S input]
  have he := sturmProjectionDegreeGuards_spec f a b ha hb (S := source) (q := B.q) (base := B.base)
    B.columns seed hS hCapLeft hCapRight row d
  cases side <;> exact he

end SturmProjectionBranch

end RelativizedClasses
