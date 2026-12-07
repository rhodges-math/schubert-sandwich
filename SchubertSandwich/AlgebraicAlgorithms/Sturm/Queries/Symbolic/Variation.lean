import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Endpoint

/-! # The two finite endpoint variations are determined by polynomial signs -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- The endpoint reader queries one polynomial per active row. -/
noncomputable def endpointSigns (sign : R → Option Bool) (a b : SymbolicSturmRow R)
    (m n : ℕ) (degrees : List ℕ) (negative : Bool) : List (Option Bool) :=
  List.ofFn fun i : Fin degrees.length => sign (a.endpointTest b m n degrees negative i.val)

/-- When the second row is zero the endpoint difference is zero. -/
noncomputable def endpointDifference (sign : R → Option Bool) (a b : SymbolicSturmRow R)
    (m n : ℕ) (degrees : List ℕ) (zeroSecond : Bool) : ℤ :=
  if zeroSecond then 0 else
    (signVariation (endpointSigns sign a b m n degrees true) : ℤ) -
      signVariation (endpointSigns sign a b m n degrees false)

/-- For coprime specialized rows, symbolic endpoint tests recover the corresponding Sturm sequence
signs. -/
theorem endpointSigns_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0) (hq : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f)) (negative : Bool) :
    let p := a.specialize f
    let q := b.specialize f
    endpointSigns (evaluationSign ∘ f) a b p.natDegree q.natDegree (sturmDegreeList p q) negative =
      (sturmSeq p q).map (fun r =>
        evaluationSign ((if negative then (-1) ^ r.natDegree else 1) * r.leadingCoeff)) := by
  intro p q
  let seq := sturmSeq p q
  let degrees := sturmDegreeList p q
  let leading := sturmReconstructedLeading p q
  have hD : degrees = seq.map natDegree := sturmDegreeList_eq hp hq hdeg hcop
  have hL : leading = seq.map leadingCoeff := sturmReconstructedLeading_eq hp hq hdeg hcop
  apply List.ext_getElem
  · rw [endpointSigns, List.length_ofFn, List.length_map]
    exact (congrArg List.length hD).trans (List.length_map natDegree)
  intro i hi hj
  have h : i < seq.length := by simpa only [List.length_map, seq] using hj
  have hiD : i < degrees.length := by rw [hD, List.length_map]; exact h
  have hiL : i < leading.length := by rw [hL, List.length_map]; exact h
  simp only [endpointSigns, List.getElem_ofFn, List.getElem_map, Function.comp_apply]
  rw [endpointTest_spec f a b ha hb hp hq hdeg hcop negative i h]
  change evaluationSign ((if negative then (-1) ^ degrees.getD i 0 else 1) *
    leading.getD i 0) = _
  rw [List.getD_eq_getElem _ _ hiD, List.getD_eq_getElem _ _ hiL]
  simp only [hD, hL, List.getElem_map]
  rfl

/-- This evaluator uses just the polynomial endpoint signs and their variations. -/
theorem endpointDifference_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0)
    (hdeg : b.specialize f ≠ 0 → (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f)) :
    let p := a.specialize f
    let q := b.specialize f
    endpointDifference (evaluationSign ∘ f) a b p.natDegree q.natDegree
      (sturmDegreeList p q) (decide (q = 0)) = determinantEndpointQuery evaluationSign p q := by
  intro p q
  by_cases hq : q = 0
  · simp only [endpointDifference, determinantEndpointQuery, hq, decide_true, ite_true]
  rw [endpointDifference, decide_eq_false hq]
  simp only [Bool.false_eq_true, ite_false]
  rw [endpointSigns_spec f a b ha hb hp hq (hdeg hq) hcop true,
    endpointSigns_spec f a b ha hb hp hq (hdeg hq) hcop false,
    determinantEndpointQuery_eq evaluationSign hp hdeg hcop]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul]

end SymbolicSturmRow

end PolynomialSystems
