import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.DistinctComplexRootList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.IntegralLayers
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.MultiplicityUnion

/-! # The complex approximation list with multiplicity -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- Read the integral squarefree layers in order and concatenate their
pairing outputs. -/
noncomputable def neffComplexRootList (p : ℤ[X]) (width precision : ℕ) : List GaussianRational :=
  (List.range p.natDegree).flatMap fun j =>
    neffDistinctComplexRootList (integralDerivativeLayer p (j + 1))
      (integerMonicFactorCoefficientBits p.natDegree width) precision

private theorem coe_flatMap_range {α : Type*} (f : ℕ → List α) (n : ℕ) :
    ((List.range n).flatMap f : Multiset α) = ∑ j ∈ range n, (f j : Multiset α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← Multiset.coe_add, Finset.sum_range_succ, ih]
    simp

private theorem multisetRel_finsetSum {α β ι : Type*} {r : α → β → Prop} (s : Finset ι)
    (a : ι → Multiset α) (b : ι → Multiset β)
    (h : ∀ i ∈ s, Multiset.Rel r (a i) (b i)) :
    Multiset.Rel r (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Multiset.Rel.zero : Multiset.Rel r 0 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The complete ordered list approximates the roots of the integral
polynomial, counting multiplicities. -/
theorem neffComplexRootList_accuracy {p : ℤ[X]} (hp : p ≠ 0) (width precision : ℕ)
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ width) :
    Multiset.Rel (fun x y : ℂ => ‖y - x‖ ≤ 1 / (2 : ℝ) ^ (precision + 1))
      (p.map (Int.castRingHom ℂ)).roots
      ((neffComplexRootList p width precision).map GaussianRational.toComplex : Multiset ℂ) := by
  let Q := p.map (Int.castRingHom ℚ)
  let f := Rat.castHom ℂ
  let g := fun j => integralDerivativeLayer p (j + 1)
  let A := fun j => ((derivativePrefixLayer Q (j + 1)).map f).roots
  let output := fun j => neffDistinctComplexRootList (g j)
    (integerMonicFactorCoefficientBits p.natDegree width) precision
  let B := fun j => ((output j).map GaussianRational.toComplex : Multiset ℂ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hd : Q.natDegree = p.natDegree := natDegree_map_eq_of_injective hinj p
  have hf : Q.map f = p.map (Int.castRingHom ℂ) := by
    dsimp only [Q, f]
    rw [Polynomial.map_map]
    congr 1
  have hs := sum_derivativePrefixLayer_roots_map f hQ
  rw [hd, hf] at hs
  have hOutput : ((neffComplexRootList p width precision).map GaussianRational.toComplex
    : Multiset ℂ) =
      ∑ j ∈ range p.natDegree, B j := by
    change (((List.range p.natDegree).flatMap output).map GaussianRational.toComplex
      : Multiset ℂ) = _
    rw [List.map_flatMap, coe_flatMap_range]
  rw [← hs, hOutput]
  change Multiset.Rel _ (∑ j ∈ range p.natDegree, A j) (∑ j ∈ range p.natDegree, B j)
  apply multisetRel_finsetSum
  intro j hj
  have hj' : j + 1 ≤ p.natDegree := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  obtain ⟨hsep, hroots⟩ := integralDerivativeLayer_roots hp (Nat.zero_lt_succ _) hj' width hcoeff
  obtain ⟨hn, _, hh⟩ := integralDerivativeLayer_spec hp (j + 1) width hcoeff
  have h := neffDistinctComplexRootList_accuracy hn
    (integerMonicFactorCoefficientBits p.natDegree width) precision hh hsep
  rw [hroots] at h
  exact h

end PolynomialSystems
