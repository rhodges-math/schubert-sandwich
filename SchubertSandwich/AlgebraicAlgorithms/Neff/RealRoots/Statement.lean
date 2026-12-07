import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.DenseInput
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.IntegralRealRootList
import Mathlib.Data.List.GetD

/-! # Indexed approximation of the distinct real roots

Neff's real-root algorithm returns one approximation to each distinct real root of an integer
polynomial. Each approximation is rounded to a signed dyadic number with denominator
`2 ^ (precision + 2)`. The list is padded by zeros up to the degree, so the root index is an
element of `Fin degree`, and only the first `realRootCount` entries are approximations.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems

/-- Neff's ordered list of approximations to the distinct real roots, before rounding. Each
entry is within `2 ^ (-(precision + 1))` of its root. -/
noncomputable def RootApproximationData.neffRealRationalList (input : RootApproximationData) :
    List ℚ :=
  neffIntegralRealRootList input.integralPolynomial input.coefficientBits (input.precision + 1)

/-- The number of distinct real roots, which is the length of the real-root list. -/
noncomputable def RootApproximationData.realRootCount (input : RootApproximationData) : ℕ :=
  input.neffRealRationalList.length

/-- The rounded approximation at a root index, with zero imaginary part. Indices beyond the
number of distinct real roots give zero. -/
noncomputable def RootApproximationData.neffRealNumerators (input : RootApproximationData)
    (i : Fin input.degree) : ComplexDyadicNumerators :=
  GaussianRational.dyadicNumerators ⟨input.neffRealRationalList.getD i.val 0, 0⟩
    input.precision

/-- Real roots of the integral polynomial are the real points where the input vanishes. -/
private theorem integral_isRoot_iff (input : RootApproximationData) (x : ℝ) :
    (input.integralPolynomial.map (Int.castRingHom ℝ)).IsRoot x ↔
      input.polynomial.IsRoot (x : ℂ) := by
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have h := Polynomial.hom_eval₂ input.integralPolynomial (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [hcomp] at h
  rw [← input.integralPolynomial_map, IsRoot.def, IsRoot.def, eval_map, eval_map]
  change _ ↔ input.integralPolynomial.eval₂ (Int.castRingHom ℂ) (Complex.ofRealHom x) = 0
  rw [← h, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero]

/-- The real-root list is no longer than the degree. -/
theorem RootApproximationData.realRootCount_le (input : RootApproximationData) :
    input.realRootCount ≤ input.degree := by
  classical
  obtain ⟨exact, hinj, hroot, _, _⟩ := neffIntegralRealRootList_spec
    input.integralPolynomial_ne_zero input.coefficientBits (input.precision + 1)
    input.integralPolynomial_height
  let P := input.integralPolynomial.map (Int.castRingHom ℝ)
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
    input.integralPolynomial_ne_zero
  have hmem (i : Fin input.neffRealRationalList.length) : exact i ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP]
    exact (hroot (exact i)).mpr ⟨i, rfl⟩
  have hcard : input.realRootCount ≤ P.roots.toFinset.card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) (fun i => exact i)
      (fun i _ => hmem i) (fun i _ j _ e => hinj e)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  calc
    _ ≤ P.roots.toFinset.card := hcard
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = input.degree := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
        input.integralPolynomial_natDegree]

/-- One rounded entry approximates the exact root that the unrounded entry approximates. -/
private theorem realNumerators_round (input : RootApproximationData) {x : ℚ} {r : ℝ}
    (hr : input.polynomial.IsRoot (r : ℂ))
    (hx : |(x : ℝ) - r| ≤ (1 / 2 : ℝ) ^ (input.precision + 1)) :
    let z := GaussianRational.dyadicNumerators ⟨x, 0⟩ input.precision
    |(z.1 : ℝ) / 2 ^ (input.precision + 2) - r| ≤ 1 / 2 ^ input.precision ∧
      ∀ imag, (z.coordinate imag).natAbs < 2 ^ input.numeratorBits := by
  intro z
  have hz : ‖GaussianRational.toComplex ⟨x, 0⟩ - (r : ℂ)‖ ≤
      (1 : ℝ) / (2 : ℝ) ^ (input.precision + 1) := by
    have hc : GaussianRational.toComplex ⟨x, 0⟩ - (r : ℂ) = (((x : ℝ) - r : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [GaussianRational.toComplex]
    rw [hc, Complex.norm_real, Real.norm_eq_abs, one_div, ← inv_pow]
    simpa only [one_div] using hx
  have h := input.floorApproximation_spec hr hz
  rw [← GaussianRational.dyadicNumerators_eq] at h
  refine ⟨?_, h.2⟩
  refine le_trans ?_ h.1
  have hre := Complex.abs_re_le_norm (z.value input.precision - (r : ℂ))
  simpa [ComplexDyadicNumerators.value, z] using hre

/-- The rounded list approximates each distinct real root exactly once, within
`2 ^ (-precision)`, and every coordinate fits the output width. -/
theorem RootApproximationData.neffRealNumerators_spec (input : RootApproximationData) :
    input.realRootCount ≤ input.degree ∧
      (∃ roots : Fin input.degree → ℝ,
        (∀ i j, i.val < input.realRootCount → j.val < input.realRootCount →
          roots i = roots j → i = j) ∧
        (∀ x : ℝ, input.polynomial.IsRoot (x : ℂ) ↔
          ∃ i, i.val < input.realRootCount ∧ roots i = x) ∧
        ∀ i, i.val < input.realRootCount →
          |((input.neffRealNumerators i).1 : ℝ) / 2 ^ (input.precision + 2) - roots i| ≤
            1 / 2 ^ input.precision) ∧
      (∀ i, (input.neffRealNumerators i).2 = 0) ∧
      ∀ i imag, ((input.neffRealNumerators i).coordinate imag).natAbs <
        2 ^ input.numeratorBits := by
  classical
  obtain ⟨exact, hinj, hroot, herror, _⟩ := neffIntegralRealRootList_spec
    input.integralPolynomial_ne_zero input.coefficientBits (input.precision + 1)
    input.integralPolynomial_height
  let L := input.neffRealRationalList
  let n := input.realRootCount
  have hn : n = L.length := rfl
  let roots : Fin input.degree → ℝ := fun i =>
    if h : i.val < n then exact ⟨i.val, h⟩ else 0
  have hroots (i : Fin input.degree) (h : i.val < n) : roots i = exact ⟨i.val, h⟩ := by
    simp [roots, h]
  have hIsRoot (i : Fin L.length) : input.polynomial.IsRoot (exact i : ℂ) :=
    (integral_isRoot_iff input _).mp ((hroot (exact i)).mpr ⟨i, rfl⟩)
  have hEntry (i : Fin input.degree) (h : i.val < n) :
      |(L.getD i.val 0 : ℝ) - exact ⟨i.val, h⟩| ≤ (1 / 2 : ℝ) ^ (input.precision + 1) := by
    rw [List.getD_eq_getElem _ _ h]
    exact herror ⟨i.val, h⟩
  refine ⟨input.realRootCount_le, ⟨roots, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hi hj e
    rw [hroots i hi, hroots j hj] at e
    have hv := congrArg Fin.val (hinj e)
    exact Fin.ext hv
  · intro x
    rw [← integral_isRoot_iff, hroot]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k.val < input.degree := k.isLt.trans_le input.realRootCount_le
      exact ⟨⟨k.val, hk⟩, k.isLt, by rw [hroots _ k.isLt]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, (hroots i hi).symm⟩
  · intro i hi
    rw [hroots i hi]
    exact (realNumerators_round input (hIsRoot _) (hEntry i hi)).1
  · intro i
    change ⌊(2 : ℚ) ^ (input.precision + 2) * 0⌋ = 0
    simp
  · intro i imag
    by_cases hi : i.val < n
    · exact (realNumerators_round input (hIsRoot _) (hEntry i hi)).2 imag
    · have hd : L.getD i.val 0 = 0 := List.getD_eq_default _ _ (by omega)
      have hz : input.neffRealNumerators i = (0, 0) := by
        change GaussianRational.dyadicNumerators ⟨L.getD i.val 0, 0⟩ input.precision = _
        rw [hd]
        simp [GaussianRational.dyadicNumerators]
      rw [hz]
      cases imag <;> simp [ComplexDyadicNumerators.coordinate]

/-- One uniformly readable list of approximations to the distinct real roots. The machine
returns any requested bit of any entry, reading the input coefficients on request. The entries
past the number of distinct real roots are padding. -/
def NeffIndexedRealRootApproximation : Prop :=
  ∃ (count : RootApproximationData → ℕ)
    (approx : (input : RootApproximationData) → Fin input.degree → ℤ)
    (k : ℕ) (machine : TM k) (constant power : ℕ), 0 < constant ∧
    ∀ input,
      count input ≤ input.degree ∧
      (∃ roots : Fin input.degree → ℝ,
        (∀ i j, i.val < count input → j.val < count input → roots i = roots j → i = j) ∧
        (∀ x : ℝ, input.polynomial.IsRoot (x : ℂ) ↔ ∃ i, i.val < count input ∧ roots i = x) ∧
        ∀ i, i.val < count input →
          |(approx input i : ℝ) / 2 ^ (input.precision + 2) - roots i| ≤
            1 / 2 ^ input.precision) ∧
      (∀ i, (approx input i).natAbs < 2 ^ input.numeratorBits) ∧
      ∀ (i : Fin input.degree) (bit : Fin (input.numeratorBits + 1)),
        DecidesBitWithin machine
          (indexedReadRequest input.shape (input.bitIndex i false bit) input.literals)
          (ComplexDyadicNumerators.bit (approx input i, 0) false bit.val)
          (constant * input.parameterSize ^ power)

end RelativizedClasses
