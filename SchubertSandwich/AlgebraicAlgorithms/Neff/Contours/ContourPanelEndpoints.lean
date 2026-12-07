import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPointSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # Composition of a contour point with a parameter generator -/

namespace RelativizedClasses

open Complexity PolynomialSystems

namespace LayerSchedule

/-- A constant-word stage can share the literal word of another arm. -/
abbrev ignoreLiterals (S : LayerSchedule) (length : ℕ) : LayerSchedule :=
  (bitSource length).routeInto S (fun _ => .constant false)

/-- A stage with no literals gives the same output in every larger input frame. -/
theorem ignoreLiterals_eval {S : LayerSchedule} {length : ℕ} (h : S.literalCount = 0)
    (input : Fin length → Bool) (i : Fin S.resultCount) :
    (S.ignoreLiterals length).circuit.eval input i =
      S.circuit.eval (fun k => (Fin.elim0 (k.cast h) : Bool)) i := by
  rw [eval_eq_contents, routeInto_contents, eval_eq_contents]
  congr 1
  funext k
  exact Fin.elim0 (k.cast h)

/-- Read the consecutive words of two parallel outputs, even if their lengths differ. -/
theorem parallelPair_append {A B : LayerSchedule} (h : B.literalCount = A.literalCount)
    (input : Fin A.literalCount → Bool)
    (left : Fin A.resultCount → Bool) (right : Fin B.resultCount → Bool)
    (hl : ∀ j, A.circuit.eval input j = left j)
    (hr : ∀ j : Fin B.resultCount, B.circuit.eval (input ∘ Fin.cast h) j = right j) :
    (fun j : Fin (A.resultCount + B.resultCount) =>
      (A.parallelPair B).contents input (A.parallelPair B).depth j.val) =
      (bitSource A.resultCount).carryInputs left right := by
  funext i
  unfold carryInputs
  by_cases hi : i.val < A.resultCount
  · rw [dite_eq_left hi]
    let j : Fin A.resultCount := ⟨i.val,hi⟩
    have out := parallelPair_left (a := A) (b := B) h input j
    rw [eval_eq_contents] at out
    exact out.trans ((hl j).trans (bitSource_contents left j).symm)
  · rw [dite_eq_right hi]
    let j : Fin B.resultCount := ⟨i.val - A.resultCount, by
      have hh := i.isLt
      omega⟩
    have e : i.val = A.resultCount + j.val := by
      change _ = A.resultCount + (i.val - A.resultCount)
      omega
    have out := parallelPair_right (a := A) (b := B) h input j
    rw [eval_eq_contents] at out
    exact (congrArg ((A.parallelPair B).contents input (A.parallelPair B).depth) e).trans
      (out.trans (hr j))

end LayerSchedule

/-- A constant stage's input can be chosen to match the other arm without extra data. -/
theorem LayerDirectory.ignoreLiterals {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {length : List Bool → ℕ} (hl : DirectoryNat length) :
    LayerDirectory (fun x => (S x).ignoreLiterals (length x)) :=
  (LayerDirectory.source hl).routeInto hS (fun {_shape _layer _wire} _ _ _ => .constant false)

private abbrev F (q : ℕ) := 3 * 2 ^ q

private theorem carryInputs_retained_cast {s : LayerSchedule} {m n : ℕ}
    (input : Fin s.literalCount → Bool) (right : Fin n → Bool) (h : m = n)
    (wire : Fin (s.width + m)) (wire' : Fin (s.width + n)) (hw : wire.val = wire'.val) :
    s.carryInputs input (fun k => right (k.cast h)) wire = s.carryInputs input right wire' := by
  subst h
  have e : wire = wire' := Fin.ext hw
  subst e
  rfl

/-- Combine two packed contour vertices with the independently generated parameter. -/
abbrev contourParameterizedPoint (q : ℕ) (parameter : LayerSchedule) : LayerSchedule :=
  ((bitSource (2 * F q)).parallelPair (parameter.ignoreLiterals (2 * F q))).routeInto
    (fractionContourPointSchedule q) AddressedGate.copy

/-- The parameter appended to a pair of vertices has the standard three-record representation. -/
theorem gaussianFractionThreeBits {q : ℕ} (a b t : GaussianFraction)
    (i : Fin (3 * F q)) :
    (bitSource (2 * F q)).carryInputs
      (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b))
      (gaussianFractionRecordBits (q := q) t)
      (i.cast (by show 3 * (3 * 2 ^ q) = 2 * (3 * 2 ^ q) + 3 * 2 ^ q; omega)) =
      gaussianFractionRecordsBits (contourPointOperands a b t) i := by
  let left := carryInputs (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits b)
  let right := gaussianFractionRecordBits (q := q) t
  obtain ⟨slot, j, h⟩ := exists_block_address i
  rw [show i = ⟨slot.val * F q + j.val, block_address_lt slot j⟩ from Fin.ext h]
  have out := (bitSource_contents (gaussianFractionRecordsBits (q := q) (contourPointOperands
    a b t))
    ⟨slot.val * F q + j.val, block_address_lt slot j⟩).symm.trans
    (gaussianFractionRecordsBits_block_read (q := q) (contourPointOperands a b t) slot j)
  change (bitSource (2 * F q)).carryInputs left right _ = _
  rw [out]
  by_cases h₀ : slot.val = 0
  · rw [contourPointOperands, ite_eq_left h₀]
    have e : slot.val * F q + j.val = j.val := by rw [h₀, zero_mul, zero_add]
    simp only [LayerSchedule.carryInputs, Fin.val_cast]
    rw [dite_eq_left (by rw [e]; have := j.isLt; omega)]
    change (bitSource (2 * F q)).contents left 0 (slot.val * F q + j.val) = _
    rw [e]
    exact bitSource_carryInputs_first _ _ j
  · rw [contourPointOperands, ite_eq_right h₀]
    by_cases h₁ : slot.val = 1
    · rw [ite_eq_left h₁]
      have e : slot.val * F q + j.val = F q + j.val := by rw [h₁, one_mul]
      simp only [LayerSchedule.carryInputs, Fin.val_cast]
      rw [dite_eq_left (by rw [e]; have := j.isLt; omega)]
      change (bitSource (2 * F q)).contents left 0 (slot.val * F q + j.val) = _
      rw [e]
      exact bitSource_carryInputs_second _ _ j
    · rw [ite_eq_right h₁]
      have h₂ : slot.val = 2 := by have := slot.isLt; omega
      have e : slot.val * F q + j.val = 2 * F q + j.val := by rw [h₂]
      simp only [LayerSchedule.carryInputs, Fin.val_cast]
      rw [dite_eq_right (by rw [e]; omega)]
      exact congrArg right (Fin.ext (by
        change slot.val * F q + j.val - 2 * F q = j.val; rw [e, Nat.add_sub_cancel_left]))

/-- A generator of the parameter record gives the corresponding exact contour point. -/
theorem contourParameterizedPoint_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) {P : LayerSchedule}
    (hL : P.literalCount = 0) (hR : P.resultCount = F q)
    (a b t : GaussianFraction)
    (hp : ∀ j : Fin (F q), P.circuit.eval (fun k => (Fin.elim0 (k.cast hL) : Bool))
      (j.cast hR.symm) = gaussianFractionRecordBits t j) (i : Fin (F q)) :
    (contourParameterizedPoint q P).circuit.eval
      (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b)) i =
        gaussianFractionRecordBits (fractionContourPoint a b t) i := by
  let A := bitSource (2 * F q)
  let B := P.ignoreLiterals (2 * F q)
  let S := fractionContourPointSchedule q
  let left := carryInputs (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits b)
  let right := gaussianFractionRecordBits (q := q) t
  have load : (fun j : Fin S.literalCount => (AddressedGate.copy j.val).eval
      ((A.parallelPair B).contents left (A.parallelPair B).depth)) =
      gaussianFractionRecordsBits (contourPointOperands a b t) := by
    have out := LayerSchedule.parallelPair_append (A := A) (B := B) rfl left left
      (fun j => right (j.cast hR))
      (fun j => (A.eval_eq_contents left j).trans (bitSource_contents left j))
      (fun j => (P.ignoreLiterals_eval hL _ j).trans (hp (j.cast hR)))
    funext j
    have e : S.literalCount = A.resultCount + B.resultCount := by
      change 3 * F q = 2 * F q + P.resultCount
      rw [hR]
      omega
    refine (congrFun out (j.cast e)).trans ?_
    refine Eq.trans ?_ (gaussianFractionThreeBits a b t j)
    refine carryInputs_retained_cast (s := bitSource A.resultCount) left right hR _ _ ?_
    rfl
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth i.val = _
  rw [load, ← S.eval_eq_contents]
  exact fractionContourPointSchedule_eval hq a b t i

/-- Descriptor composition for the stage that computes the parameter and interpolates. -/
theorem contourParameterizedPointDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    {parameter : List Bool → LayerSchedule} (hp : LayerDirectory parameter) :
    LayerDirectory (fun x => contourParameterizedPoint (q x) (parameter x)) := by
  let n := (DirectoryNat.constant 2).mul ((DirectoryNat.constant 3).mul (DirectoryNat.twoPow hq))
  exact ((LayerDirectory.source n).parallelPair (hp.ignoreLiterals n)).routeInto
    (fractionContourPointDirectory hq) (fun {_shape _layer _wire} _ _ j => .copy j)

end RelativizedClasses
