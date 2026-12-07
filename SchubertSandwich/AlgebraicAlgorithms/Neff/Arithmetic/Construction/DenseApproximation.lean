import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.DenseInput
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.ComplexRootList
import Mathlib.Data.List.GetD

/-! # The ordered signed-dyadic approximation list for dense input -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

/-- The rational approximants before final dyadic rounding. -/
noncomputable def RootApproximationData.neffRationalList (input : RootApproximationData) :
    List GaussianRational :=
  neffComplexRootList input.integralPolynomial input.coefficientBits input.precision

/-- Select and round a single entry of the same ordered approximation list. -/
noncomputable def RootApproximationData.neffNumerators (input : RootApproximationData)
    (i : Fin input.degree) : ComplexDyadicNumerators :=
  (input.neffRationalList.getD i.val 0).dyadicNumerators input.precision

private theorem RootApproximationData.neffRationalList_match (input : RootApproximationData) :
    Multiset.Rel (fun x y : ℂ => ‖y - x‖ ≤ 1 / (2 : ℝ) ^ (input.precision + 1))
      input.polynomial.roots (input.neffRationalList.map GaussianRational.toComplex : Multiset
        ℂ) := by
  rw [← input.integralPolynomial_map]
  exact neffComplexRootList_accuracy input.integralPolynomial_ne_zero
    input.coefficientBits input.precision input.integralPolynomial_height

/-- The ordered list has one entry per root with multiplicity. -/
theorem RootApproximationData.neffRationalList_length (input : RootApproximationData) :
    input.neffRationalList.length = input.degree := by
  have h := Multiset.card_eq_card_of_rel input.neffRationalList_match
  rw [IsAlgClosed.card_roots_eq_natDegree, input.natDegree_polynomial, Multiset.coe_card,
    List.length_map] at h
  exact h.symm

/-- All dyadic approximants meet the requested error and fit the output fields.
The matching complex list has exactly the original roots with multiplicity. -/
theorem RootApproximationData.neffNumerators_spec (input : RootApproximationData) :
    (∃ roots : Fin input.degree → ℂ, (List.ofFn roots : Multiset ℂ) = input.polynomial.roots ∧
      ∀ i, ‖(input.neffNumerators i).value input.precision - roots i‖ ≤
        (1 : ℝ) / (2 : ℝ) ^ input.precision) ∧
    (∀ i imag, ((input.neffNumerators i).coordinate imag).natAbs < 2 ^ input.numeratorBits) := by
  obtain ⟨l, hl, hmatch⟩ := exists_orderedLeft_of_multisetRel input.neffRationalList_match
  have hlen : l.length = input.degree := hmatch.length_eq.trans
    (by rw [List.length_map, input.neffRationalList_length])
  let roots : Fin input.degree → ℂ := fun i => l.get (Fin.cast hlen.symm i)
  have hlist : List.ofFn roots = l := (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)
  have hroot {i : Fin input.degree} : input.polynomial.IsRoot (roots i) := by
    have hm : roots i ∈ l := List.get_mem l (Fin.cast hlen.symm i)
    have ht : roots i ∈ (l : Multiset ℂ) := hm
    rw [hl] at ht
    exact isRoot_of_mem_roots ht
  have hspec (i : Fin input.degree) := by
    have hi : i.val < input.neffRationalList.length := by
      rw [input.neffRationalList_length]
      exact i.isLt
    have hi' : i.val < (input.neffRationalList.map GaussianRational.toComplex).length := by
      rwa [List.length_map]
    have he := hmatch.get (i := i.val) (by rw [hlen]; exact i.isLt) hi'
    have hz : ‖(input.neffRationalList.getD i.val 0).toComplex - roots i‖ ≤
        (1 : ℝ) / (2 : ℝ) ^ (input.precision + 1) := by
      rw [List.getD_eq_getElem _ _ hi]
      simpa only [roots, List.get_eq_getElem, Fin.val_cast, List.getElem_map] using he
    have hh := input.floorApproximation_spec hroot hz
    rw [← GaussianRational.dyadicNumerators_eq] at hh
    exact hh
  exact ⟨⟨roots, by rwa [hlist], fun i => (hspec i).1⟩, fun i => (hspec i).2⟩

end RelativizedClasses
