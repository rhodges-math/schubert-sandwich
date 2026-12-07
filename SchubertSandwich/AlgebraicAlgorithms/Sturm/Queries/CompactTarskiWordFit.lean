import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatchTarski
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # A compact degree bank computes its Tarski answer without word overflow -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- A signed integer is extended by repeating its old high bit. -/
theorem modularBit_signedExtend {w v : ℕ} {z : ℤ} (hw : 0 < w)
    (h : signedWordFits w z) (j : Fin v) :
    modularBit (z : ZMod (2 ^ v)) j =
      modularBit (z : ZMod (2 ^ w)) ⟨min j.val (w - 1), by omega⟩ := by
  let first : Fin w := ⟨0, hw⟩
  have he := modularBit_signedRightShift_width hw h j.val first
  rw [modularBit_intCast] at he
  rw [modularBit_intCast]
  simpa only [signedModularBit, show first.val = 0 from rfl, Int.shiftRight_zero,
    Nat.add_zero] using he

/-- The length of the reduced first row's chain bounds the signed Tarski answer. -/
theorem compactTarskiWord_fits {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) (e : ℕ) :
    let p := a.specialize f
    let g := b.specialize f
    let tags := SymbolicSturmRow.tarskiTags p g
    ((a.tarskiFirst b tags).specialize f).natDegree < 2 ^ e →
      signedWordFits (2 ^ e) (determinantRealQuery p g) := by
  intro p g tags hDegree
  let left := a.tarskiFirst b tags
  let right := a.tarskiSecond b tags
  let u := left.specialize f
  let v := right.specialize f
  let degrees := sturmDegreeList u v
  have hLen : degrees.length ≤ 2 ^ e := by
    calc
      _ ≤ u.natDegree + 1 := by
        unfold degrees sturmDegreeList
        exact (List.length_filter_le _ _).trans_eq (by simp)
      _ ≤ 2 ^ e := Nat.succ_le_of_lt hDegree
  have he := SymbolicSturmRow.tarskiEndpointDifference_spec f a b ha hb hp
  change SymbolicSturmRow.endpointDifference (evaluationSign ∘ f) left right u.natDegree v.natDegree
    degrees (decide (v = 0)) = determinantRealQuery p g at he
  rw [← he, SymbolicSturmRow.endpointDifference]
  by_cases hz : v = 0
  · rw [decide_eq_true hz, ite_eq_left rfl]
    have hPow : (0 : ℤ) < 2 ^ (2 ^ e - 1) := by positivity
    exact ⟨neg_nonpos.mpr hPow.le, hPow⟩
  · rw [decide_eq_false hz, ite_eq_right Bool.false_ne_true]
    let l := SignType.sign (f (left.coefficientSign u.natDegree))
    let r := SignType.sign (f (right.coefficientSign v.natDegree))
    let factor := fun i => SignType.sign (f (left.localLeadingTest right u.natDegree v.natDegree
      degrees i))
    have hFit := sturmVariationDifference_fits (q := e) (sturmEndpointFeed degrees l r factor true)
      (sturmEndpointFeed degrees l r factor false)
    have hNeg := sturmEndpointFeed_variation f left right u.natDegree v.natDegree degrees true hLen
    have hPos := sturmEndpointFeed_variation f left right u.natDegree v.natDegree degrees false hLen
    dsimp only at hNeg hPos
    change LinearProgramming.Fits (2 ^ e)
      ((signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ e) degrees l r factor true)) : ℤ) -
        signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ e) degrees l r factor false))) at hFit
    unfold l r factor at hFit
    rw [hNeg, hPos] at hFit
    exact ⟨(abs_lt.mp hFit).1.le, (abs_lt.mp hFit).2⟩

end RelativizedClasses
