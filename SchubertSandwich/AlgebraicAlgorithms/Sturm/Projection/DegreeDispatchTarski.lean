import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatch
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadTarski

/-! # The degree dispatch returns one signed Tarski word -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- The matching arm exists at the usual row-major address. -/
def sturmDegreeArmAddress {q : ℕ} (left right : Fin (2 ^ q)) : Fin (2 ^ (q + q)) :=
  ⟨left.val * 2 ^ q + right.val, sturmDegreeArm_count q ▸ block_address_lt left right⟩

/-- The row-major index of a degree pair decodes to those two degrees in the addressed arm. -/
theorem sturmDegreeArmAddress_matches {q : ℕ} (base : ℕ) (columns : ℕ → SturmEndpointColumns)
    (left right : Fin (2 ^ q)) :
    let b := sturmDegreeArm q base columns (sturmDegreeArmAddress left right).val
    b.leftDegree = left.val ∧ b.rightDegree = right.val :=
  ⟨block_address_div left right, block_address_mod left right⟩

/-- Only the row-major index of the given degree pair decodes to both of those degrees. -/
theorem sturmDegreeArmAddress_unique {q : ℕ} {base : ℕ} {columns : ℕ → SturmEndpointColumns}
    (left right : Fin (2 ^ q)) (arm : Fin (2 ^ (q + q))) :
    let b := sturmDegreeArm q base columns arm.val
    b.leftDegree = left.val → b.rightDegree = right.val → arm = sturmDegreeArmAddress left
      right := by
  intro b hl hr
  apply Fin.ext
  change arm.val / 2 ^ q = left.val at hl
  change arm.val % 2 ^ q = right.val at hr
  have h := Nat.div_add_mod arm.val (2 ^ q)
  rw [Nat.mul_comm (2 ^ q), hl, hr] at h
  exact h.symm

/-- If one degree pair carries the word, every output bit equals the corresponding bit of that
word. -/
theorem sturmDegreeDispatch_select (S : LayerSchedule) {q base : ℕ} (columns : ℕ →
    SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (left right bit : Fin (2 ^ q)) (value : Bool)
    (h : ∀ arm : Fin (2 ^ (q + q)),
      (sturmDegreeArmWorker q S.width base columns arm.val).circuit.eval
        (fun j => S.contents input S.depth j.val) bit =
      if arm = sturmDegreeArmAddress left right then value else false) :
    (sturmDegreeDispatch S q base columns).circuit.eval input bit = value := by
  rw [sturmDegreeDispatch_eval]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨arm, hp⟩
    rw [h arm] at hp
    split at hp
    · exact hp
    · exact (Bool.false_ne_true hp).elim
  · intro hv
    exact ⟨sturmDegreeArmAddress left right, (h _).trans (ite_eq_left rfl) |>.trans hv⟩

private theorem tarskiQuery_zero_reduced {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let g := b.specialize f
    let tags := SymbolicSturmRow.tarskiTags p g
    let left := a.tarskiFirst b tags
    let right := a.tarskiSecond b tags
    left.specialize f = 0 ∨ right.specialize f = 0 → determinantRealQuery p g = 0 := by
  intro p g tags left right hz
  have hZero : right.specialize f = 0 := by
    rcases hz with hu | hv
    · let expected := determinantNonzeroTestPart (determinantSquarefreePart p) g
      have hLeft : left.specialize f = expected := (SymbolicSturmRow.tarskiFirst_spec f a b
        ha hb hp).2
      have hRight : right.specialize f = determinantPolynomialRemainder (expected.derivative
        * g) expected :=
        (SymbolicSturmRow.tarskiSecond_spec f a b ha hb hp).2
      have he : expected = 0 := hLeft.symm.trans hu
      rw [hRight, he, determinantPolynomialRemainder_eq]
      simp
    · exact hv
  have hQuery := SymbolicSturmRow.tarskiEndpointDifference_spec f a b ha hb hp
  change SymbolicSturmRow.endpointDifference (evaluationSign ∘ f) left right (left.specialize
    f).natDegree
    (right.specialize f).natDegree (sturmDegreeList (left.specialize f) (right.specialize f))
    (decide (right.specialize f = 0)) = determinantRealQuery p g at hQuery
  rw [SymbolicSturmRow.endpointDifference, decide_eq_true hZero, ite_eq_left (show true
    = true from rfl)] at hQuery
  exact hQuery.symm

/-- All degree branches can be evaluated on one previous projection row. -/
theorem sturmDegreeDispatch_tarskiEval {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (S : LayerSchedule) {q base : ℕ} (columns : ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (bit : Fin (2 ^ q)) :
    let p := a.specialize f
    let g := b.specialize f
    let tags := SymbolicSturmRow.tarskiTags p g
    let left := a.tarskiFirst b tags
    let right := a.tarskiSecond b tags
    let u := left.specialize f
    let v := right.specialize f
    (∀ arm : Fin (2 ^ (q + q)), SturmEndpointSignReads f left right (arm.val / 2 ^ q)
      (arm.val % 2 ^ q)
      (2 ^ q) (columns arm.val) (S.contents input S.depth) base) →
    u.natDegree < 2 ^ q → v.natDegree < 2 ^ q →
    (sturmDegreeDispatch S q base columns).circuit.eval input bit =
      modularBit (determinantRealQuery p g : ZMod (2 ^ (2 ^ q))) bit := by
  intro p g tags left right u v h hU hV
  let source := bitSource S.width
  let seed := fun i : Fin S.width => S.contents input S.depth i.val
  let value := modularBit (determinantRealQuery p g : ZMod (2 ^ (2 ^ q))) bit
  have hArms (arm : Fin (2 ^ (q + q))) :
      (sturmDegreeArmWorker q S.width base columns arm.val).circuit.eval seed bit =
        if u ≠ 0 ∧ u.natDegree = arm.val / 2 ^ q ∧ v ≠ 0 ∧ v.natDegree = arm.val % 2 ^ q then value
          else false := by
    let B := sturmDegreeArm q base columns arm.val
    have hPrev : SturmEndpointSignReads f left right B.leftDegree B.rightDegree B.capacity B.columns
        (source.contents seed source.depth) B.base := by
      change SturmEndpointSignReads f left right B.leftDegree B.rightDegree B.capacity B.columns
        (source.contents seed 0) B.base
      rw [sturmCopySource_contents S input]
      exact h arm
    exact B.schedule_tarskiEval f a b ha hb hp source seed (sturmDegreeArm_left_lt arm)
      (sturmDegreeArm_right_lt arm) bit hPrev hU hV
  by_cases hn : u ≠ 0 ∧ v ≠ 0
  · let m : Fin (2 ^ q) := ⟨u.natDegree, hU⟩
    let n : Fin (2 ^ q) := ⟨v.natDegree, hV⟩
    apply sturmDegreeDispatch_select S columns input m n bit value
    intro arm
    refine (hArms arm).trans ?_
    have hAddress : (u ≠ 0 ∧ u.natDegree = arm.val / 2 ^ q ∧ v ≠ 0 ∧ v.natDegree
      = arm.val % 2 ^ q) ↔
        arm = sturmDegreeArmAddress m n := by
      constructor
      · rintro ⟨_, hl, _, hr⟩
        exact sturmDegreeArmAddress_unique (base := base) (columns := columns) m n arm
          hl.symm hr.symm
      · rintro rfl
        obtain ⟨hl, hr⟩ := sturmDegreeArmAddress_matches base columns m n
        exact ⟨hn.1, hl.symm, hn.2, hr.symm⟩
    by_cases ha : arm = sturmDegreeArmAddress m n
    · rw [ite_eq_left (hAddress.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (mt hAddress.mp ha), ite_eq_right ha]
  · have hz : u = 0 ∨ v = 0 := by
      by_cases hu : u = 0
      · exact Or.inl hu
      · exact Or.inr (not_not.mp (fun hv => hn ⟨hu, hv⟩))
    have hZero : determinantRealQuery p g = 0 := tarskiQuery_zero_reduced f a b ha hb hp hz
    have hBit : value = false := by
      change modularBit (determinantRealQuery p g : ZMod (2 ^ (2 ^ q))) bit = false
      simp [hZero, modularBit]
    refine (sturmDegreeDispatch_eval S q base columns input bit).trans ?_
    refine Eq.trans (decide_eq_false ?_) hBit.symm
    rintro ⟨arm, hTrue⟩
    have hFalse := (hArms arm).trans (ite_eq_right (fun he => hn ⟨he.1, he.2.2.1⟩))
    exact Bool.false_ne_true (hFalse.symm.trans hTrue)

end RelativizedClasses
