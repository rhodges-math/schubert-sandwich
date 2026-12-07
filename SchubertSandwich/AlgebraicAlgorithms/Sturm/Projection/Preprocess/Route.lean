import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.PreprocessSiteIndex
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Accept

/-! # Addressed gates for the degree and common-factor checks -/

namespace RelativizedClasses

open PolynomialSystems

/-- Flag a mismatch when a zero claim is inconsistent, the proposed leading position vanishes or a
higher coefficient is present. -/
def sturmHighestMismatch (degree : ℕ) (zero : Bool) (wire j : ℕ) : AddressedGate :=
  if zero then
    if degree = 0 then .neg wire else .constant true
  else if j = degree then .copy wire
  else if degree < j then .neg wire else .constant false

/-- Flag a mismatch when the proposed first nonzero degree exceeds the limit, vanishes or has a
nonzero predecessor. -/
def sturmFirstMismatch (limit degree wire j : ℕ) : AddressedGate :=
  if limit < degree then .constant true
  else if j = degree then .copy wire
  else if j < degree then .neg wire else .constant false

/-- All highest-degree mismatch bits are false exactly when the proposed degree and zero tag are
accepted. -/
theorem sturmHighestMismatch_spec {cap : ℕ} (read : ℕ → Bool) (wires : Fin cap → ℕ)
    (degree : Fin cap) (zero : Bool) :
    (∀ j, (sturmHighestMismatch degree.val zero (wires j) j.val).eval read = false) ↔
      SturmHighestAccept (fun j => !read (wires j)) degree zero := by
  cases zero
  · constructor
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · have he : read (wires degree) = false := by
          simpa [sturmHighestMismatch, AddressedGate.eval] using h degree
        change (!read (wires degree)) = true
        rw [he]
        rfl
      · have he : j.val ≠ degree.val := Nat.ne_of_gt hj
        simpa [sturmHighestMismatch, he, hj, AddressedGate.eval] using h j
    · rintro ⟨hAt, hAfter⟩ j
      by_cases he : j.val = degree.val
      · obtain rfl : j = degree := Fin.ext he
        simpa [sturmHighestMismatch, AddressedGate.eval] using hAt
      · by_cases hj : degree.val < j.val
        · simpa [sturmHighestMismatch, he, hj, AddressedGate.eval] using hAfter j hj
        · simp [sturmHighestMismatch, he, hj, AddressedGate.eval]
  · by_cases h0 : degree.val = 0
    · simp [sturmHighestMismatch, SturmHighestAccept, h0, AddressedGate.eval]
    · constructor
      · intro h
        exact (Bool.false_ne_true (by
          simpa [sturmHighestMismatch, h0, AddressedGate.eval] using (h degree).symm)).elim
      · intro h
        exact (h0 h.1).elim

/-- All first-degree mismatch bits are false exactly when the candidate is the first accepted degree
within the limit. -/
theorem sturmFirstMismatch_spec {cap : ℕ} (read : ℕ → Bool) (wires : Fin cap → ℕ) (limit
    degree : Fin cap) :
    (∀ j, (sturmFirstMismatch limit.val degree.val (wires j) j.val).eval read = false) ↔
      SturmFirstAccept (fun j => !read (wires j)) limit degree := by
  by_cases hBad : limit.val < degree.val
  · constructor
    · intro h
      exact (Bool.false_ne_true (by
        simpa [sturmFirstMismatch, hBad, AddressedGate.eval] using (h degree).symm)).elim
    · intro h
      exact (not_lt_of_ge h.1 hBad).elim
  · constructor
    · intro h
      refine ⟨Nat.le_of_not_gt hBad, ?_, fun j hj => ?_⟩
      · have he : read (wires degree) = false := by
          simpa [sturmFirstMismatch, hBad, AddressedGate.eval] using h degree
        change (!read (wires degree)) = true
        rw [he]
        rfl
      · have he : j.val ≠ degree.val := Nat.ne_of_lt hj
        simpa [sturmFirstMismatch, hBad, he, hj, AddressedGate.eval] using h j
    · rintro ⟨_, hAt, hBefore⟩ j
      by_cases he : j.val = degree.val
      · obtain rfl : j = degree := Fin.ext he
        simpa [sturmFirstMismatch, hBad, AddressedGate.eval] using hAt
      · by_cases hj : j.val < degree.val
        · simpa [sturmFirstMismatch, hBad, he, hj, AddressedGate.eval] using hBefore j hj
        · simp [sturmFirstMismatch, hBad, he, hj, AddressedGate.eval]

/-- Address the zero-sign bit for the designated key, preprocessing check and candidate degree. -/
abbrev sturmPreprocessReadWire (e base columnStart key check j : ℕ) : ℕ :=
  sturmProjectionSignAddress base (columnStart + sturmPreprocessSiteAddress e key check j) 1

/-- Choose a first-passing or highest-degree mismatch gate according to the preprocessing check. -/
def sturmPreprocessCheckMismatch (e base columnStart key check j : ℕ) : AddressedGate :=
  let degree := sturmPreprocessDegree e key check
  let address := sturmPreprocessReadWire e base columnStart key check j
  if check = 2 ∨ check = 5 then
    let limit := sturmPreprocessDegree e key (if check = 2 then 0 else 3)
    sturmFirstMismatch limit degree address j
  else sturmHighestMismatch degree (sturmPreprocessZero key check) address j

/-- Read whether a projected preprocessing test is nonzero by complementing its zero flag. -/
abbrev sturmPreprocessPresent {e : ℕ} (base columnStart : ℕ) (key : SturmPreprocessKey e)
    (read : ℕ → Bool) (check : Fin 8) (j : Fin (2 ^ e)) : Bool :=
  !read (sturmPreprocessReadWire e base columnStart (sturmPreprocessKeyAddress key).val
    check.val j.val)

/-- A preprocessing check passes exactly when none of its candidate-degree gates detects a
mismatch. -/
theorem sturmPreprocessCheckMismatch_spec {e : ℕ} (base columnStart : ℕ) (key : SturmPreprocessKey
    e)
    (read : ℕ → Bool) (check : Fin 8) :
    (∀ j : Fin (2 ^ e),
      (sturmPreprocessCheckMismatch e base columnStart (sturmPreprocessKeyAddress key).val check.val
        j.val).eval read =
        false) ↔ sturmPreprocessCheckAccept key (sturmPreprocessPresent base columnStart key
          read) check := by
  let addr := fun j : Fin (2 ^ e) =>
    sturmPreprocessReadWire e base columnStart (sturmPreprocessKeyAddress key).val check.val j.val
  have hAddr (n : ℕ) (h : check.val = n) (j : Fin (2 ^ e)) :
      sturmPreprocessReadWire e base columnStart (sturmPreprocessKeyAddress key).val n j.val
        = addr j :=
    congrArg (fun k => sturmPreprocessReadWire e base columnStart (sturmPreprocessKeyAddress
      key).val k j.val) h.symm
  unfold sturmPreprocessCheckMismatch sturmPreprocessCheckAccept
  simp only [sturmPreprocessDegree_address, sturmPreprocessZero_address]
  by_cases h2 : check.val = 2
  · simp only [h2, true_or, ite_true]
    rw [show sturmPreprocessDegree e (sturmPreprocessKeyAddress key).val 0 = (key.1.1 0).val
      from sturmPreprocessDegree_address key 0]
    simp only [hAddr 2 h2]
    exact sturmFirstMismatch_spec read addr (key.1.1 0) (key.1.1 check)
  by_cases h5 : check.val = 5
  · simp [h5]
    rw [show sturmPreprocessDegree e (sturmPreprocessKeyAddress key).val 3 = (key.1.1 3).val
      from sturmPreprocessDegree_address key 3]
    simp only [hAddr 5 h5]
    exact sturmFirstMismatch_spec read addr (key.1.1 3) (key.1.1 check)
  simp only [h2, h5, or_false, ite_false]
  exact sturmHighestMismatch_spec read addr (key.1.1 check) _

end RelativizedClasses
